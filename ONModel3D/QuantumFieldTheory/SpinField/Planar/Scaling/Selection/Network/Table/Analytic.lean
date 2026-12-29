module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Canonical.Derivative
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Canonical.Derivative

/-! An analytic network table controls the differentiated words of every
coordinate with the same constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Table

open Chart Letter Strip Selection.Scale Set
open scoped Classical

private theorem expand_le {ι X : Type} [NormedAddCommGroup X]
    (v : FieldWord ι X) (n : ℕ) (w : Fin n → ι)
    (f g : List X → ℂ) (h : ∀ t, ‖f t‖ ≤ (g t).re) :
    ‖expand v n w f‖ ≤ (expand v n w g).re := by
  induction n using Nat.strong_induction_on generalizing f g with
  | ind n ih =>
    cases n with
    | zero => simpa only [expand] using h []
    | succ n =>
      simp only [expand,Complex.re_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
      apply ih _ (by omega)
      intro t
      exact h _

variable {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι] {T : ℝ → Type}
  [∀ a, NormedAddCommGroup (T a)] [∀ a, NormedSpace ℝ (T a)] [∀ a, CompleteSpace (T a)]
  {G E : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  (o : ∀ a, T a) (J : G ≃L[ℝ] E) (P : ∀ a, T a → G →L[ℝ] E)
  (Y : ∀ b a, T a → G →L[ℝ] T b) (e : ι → E)
  {ρ K : ℝ} {R : ∀ a b, T a →L[ℝ] T b} {g : T 1 → Map Ω}

/-- The factorial bound for the differentiated scalar readings is
uniform over the labels of the analytic network table. -/
theorem estimate (hρ : 0 < ρ)
    (hp : ∀ a ∈ Ioc (0:ℝ) 1, Majorant (P a) (o a) ρ K ∧ P a (o a) = J.toContinuousLinearMap)
    (hy : ∀ b ∈ Ioc (0:ℝ) 1, ∀ a ∈ Ioo 0 b,
      Majorant (Y b a) (o a) ρ (K/(b-a)) ∧ ‖Y b a (o a)‖ ≤ K/(b-a))
    (hr : Restricts o R P Y) (hg : AnalyticAt ℝ g (o 1)) :
    ∃ C > (0:ℝ), ∀ ω, Shift.Estimate C
      (Canonical.derivatives o J P Y e (fun x => (g x ω : ℂ))) := by
  obtain ⟨L,M,hL,hM,hu⟩ := control o J P Y hρ hp hy
  obtain ⟨p,A,B,hA,hB,hg',hb⟩ := series hg
  let D := max L A
  have hD : 0 < D := hL.trans_le (le_max_left _ _)
  have ht := (of_series hg' hb).increase (zero_le_one.trans hA) hB.le (le_max_right L A) le_rfl
  have hw (a b : ℝ) (ha : 0 < a) (hab : a < b) (hb : b ≤ 1) :
      Geometric (response J P Y b a) (o a) D (M/(b-a)) :=
    (hu a b ha hab hb).increase hL.le (div_pos hM (sub_pos.mpr hab)).le (le_max_left _ _) le_rfl
  obtain ⟨C,hC,hv⟩ := directions_bound hM e hw
  have hc := hr.compatible J e fun a b ha hab hb => (hu a b ha hab hb).analytic
  let bound (t : List (T 1)) : ℂ := (‖tensor g (o 1) t‖ : ℂ)
  have hbound (t : List (T 1)) : ‖bound t‖ ≤ B * Selection.Scale.weight D t := by
    simpa only [bound,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)] using ht.tensor_bound t
  obtain ⟨C₀,h₀,hest⟩ := Canonical.size _ bound hD hC hB hv hc hbound
  refine ⟨C₀,h₀,fun ω w => ?_⟩
  have hcoord (t : List (T 1)) : ‖tensor (fun x => (g x ω : ℂ)) (o 1) t‖ ≤ (bound t).re := by
    let Eω := Complex.ofRealCLM.comp (eval ω)
    have he : tensor (fun x => (g x ω : ℂ)) (o 1) t = ((tensor g (o 1) t) ω : ℂ) :=
      tensor_target hg Eω t
    rw [he,Complex.norm_real]
    exact norm_eval_le (tensor g (o 1) t) ω
  change ‖expand (state (directions o (response J P Y) e) 1) w.length w.get
    (tensor (fun x => (g x ω : ℂ)) (o 1))‖ ≤ C₀^(w.length+1) * w.length.factorial
  exact (expand_le _ _ _ _ bound hcoord).trans ((Complex.re_le_norm _).trans (hest w))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Table
end
