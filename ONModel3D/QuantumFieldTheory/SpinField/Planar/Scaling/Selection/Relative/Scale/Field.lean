module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Scale.Natural
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Scale.Normalize
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pass from the analytic maps on the spaces of measurements to
the exact field used in the recursion. Restriction is required
only for germs of the unnormalized maps at their base points. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Strip

open Set Filter Chart Selection.Scale
open scoped Topology

variable {E G ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {T : ℝ → Type} [∀ a, NormedAddCommGroup (T a)] [∀ a, NormedSpace ℝ (T a)]
    {o : ∀ a, T a} {P : ∀ a, T a → G →L[ℝ] E} {Y : ∀ b a, T a → G →L[ℝ] T b}
    {R : ∀ a b, T a →L[ℝ] T b}

def directions (o : ∀ a, T a) (U : ∀ b a, T a → E →L[ℝ] T b) (e : ι → E) :
    Strip.Field ι T := fun a b i t => (tensor (U b a) (o a) t) (e i)

structure Restricts (o : ∀ a, T a) (R : ∀ a b, T a →L[ℝ] T b)
    (P : ∀ a, T a → G →L[ℝ] E) (Y : ∀ b a, T a → G →L[ℝ] T b) : Prop where
  center : ∀ a b, 0 < a → a < b → b ≤ 1 → R a b (o a) = o b
  coordinate : ∀ a b, 0 < a → a < b → b ≤ 1 → P b ∘ R a b =ᶠ[𝓝 (o a)] P a
  source : ∀ a b c, 0 < a → a < b → b < c → c ≤ 1 → Y c b ∘ R a b =ᶠ[𝓝 (o a)] Y c a
  target : ∀ a b c, 0 < a → a < b → b < c → c ≤ 1 →
    (fun z => (R b c).comp (Y b a z)) =ᶠ[𝓝 (o a)] Y c a

variable [∀ a, CompleteSpace (T a)]

theorem Restricts.compatible (h : Restricts o R P Y) (J : G ≃L[ℝ] E) (e : ι → E)
    (hu : ∀ a b, 0 < a → a < b → b ≤ 1 → AnalyticAt ℝ (response J P Y b a) (o a)) :
    Compatible (directions o (response J P Y) e) (fun a b => (R a b).toLinearMap.toAddMonoidHom) := by
  constructor
  · intro a b c ha hab hbc hc i t
    have he := h.center a b ha hab (hbc.le.trans hc)
    have hs : response J P Y c b ∘ R a b =ᶠ[𝓝 (o a)] response J P Y c a := by
      filter_upwards [h.coordinate a b ha hab (hbc.le.trans hc),h.source a b c ha hab hbc hc]
        with z h₁ h₂
      exact congrArg₂ (fun f g => ContinuousLinearMap.comp f (back J g)) h₂ h₁
    have ht := tensor_source (o := o a) (R a b) (k := response J P Y c b)
      (by rw [he]; exact hu b c (ha.trans hab) hbc hc) t
    rw [he,tensor_congr hs] at ht
    exact DFunLike.congr_fun ht.symm (e i)
  intro a b c ha hab hbc hc i t
  let A := ContinuousLinearMap.compL ℝ E (T b) (T c) (R b c)
  have hs : A ∘ response J P Y b a =ᶠ[𝓝 (o a)] response J P Y c a := by
    filter_upwards [h.target a b c ha hab hbc hc] with z hz
    exact congrArg (fun f => ContinuousLinearMap.comp f (back J (P a z))) hz
  have ht := tensor_target (hu a b ha hab (hbc.le.trans hc)) A t
  rw [tensor_congr hs] at ht
  exact DFunLike.congr_fun ht.symm (e i)

omit [∀ a, CompleteSpace (T a)] in
theorem directions_bound {L M : ℝ} (hM : 0 < M) [Fintype ι] (e : ι → E)
    {U : ∀ b a, T a → E →L[ℝ] T b}
    (hg : ∀ a b, 0 < a → a < b → b ≤ 1 → Geometric (U b a) (o a) L (M/(b-a))) :
    ∃ C > (0:ℝ), ∀ a b, 0 < a → a < b → b ≤ 1 → ∀ i t,
      ‖directions o U e a b i t‖ ≤ C/(b-a) * Selection.Scale.weight L t := by
  let K := 1 + ∑ i, ‖e i‖
  have hK : 0 < K := by unfold K; positivity
  refine ⟨M*K,mul_pos hM hK,fun a b ha hab hb i t => ?_⟩
  have hi : ‖e i‖ ≤ K := (Finset.single_le_sum (f := fun j => ‖e j‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  have ht := (hg a b ha hab hb).tensor_bound t
  calc
    _ ≤ ‖tensor (U b a) (o a) t‖ * ‖e i‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (M/(b-a) * Selection.Scale.weight L t) * K :=
      mul_le_mul ht hi (norm_nonneg _) ((norm_nonneg _).trans ht)
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Strip
end
