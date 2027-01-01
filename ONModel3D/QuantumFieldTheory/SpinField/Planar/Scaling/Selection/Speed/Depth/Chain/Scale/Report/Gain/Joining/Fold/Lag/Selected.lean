module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Field
import Mathlib.Order.Filter.Curry
import Mathlib.Tactic.Ring

/-! Use a single filter for all lags up to a fixed number of logarithmic windows. Uniform estimates on this filter lift to the full homogeneous coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag

open Filter Asymptotics Finset Meet Selection.Path Selection.Path.Series Network
open Move
open Meet.Weight (actual start)
open Real (exp)
open scoped Topology Ring

variable {l : Filter ℕ} {w J : ℕ → ℝ} {b k n N : ℕ}
    {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

def selected (l : Filter ℕ) (w : ℕ → ℝ) (b : ℕ) : Filter (ℕ × ℕ) :=
  Filter.map (fun z : ℕ × ℕ => (z.1,min z.2 (depth w b z.1))) (l.curry ⊤)

theorem selected_iff {p : ℕ × ℕ → Prop} :
    (∀ᶠ z in selected l w b, p z) ↔ ∀ᶠ s in l, ∀ i ≤ depth w b s, p (s,i) := by
  rw [selected,eventually_map,eventually_curry_iff]
  constructor
  · intro h
    filter_upwards [h] with s hs i hi
    have ht := eventually_top.mp hs i
    simpa only [min_eq_left hi] using ht
  intro h
  filter_upwards [h] with s hs
  exact eventually_top.mpr fun i => hs _ (min_le_right i _)

theorem selected_first : Tendsto Prod.fst (selected l w b) l := by
  intro S hS
  exact selected_iff.mpr (show ∀ᶠ s in l, ∀ i ≤ depth w b s, s ∈ S from
    (show ∀ᶠ s in l, s ∈ S from hS).mono fun _ hs _ _ => hs)

theorem selected_onWindow {V : (ℕ × ℕ) → X [×n]→L[ℝ] E} {f : ℕ → X → ℕ → E}
    (he : ∀ s i x, f s x i = V (s,i) (fun _ => x))
    (h : V =O[selected l w b] fun z => w z.1 ^ N) (hk : k ≠ 0) :
    OnWindow l w k n N b f := by
  obtain ⟨C,hC,h⟩ := h.exists_pos
  refine ⟨C,hC.le,?_⟩
  filter_upwards [selected_iff.mp h.bound] with s hs x i hi
  have hf := (V (s,i)).le_of_opNorm_le (hs i hi) (fun _ => x)
  simpa only [he,prod_const,card_univ,Fintype.card_fin,norm_mul,
    Real.norm_of_nonneg (pow_nonneg (norm_nonneg x) n),mul_assoc] using
      hf.trans (le_mul_of_one_le_right ((norm_nonneg _).trans hf)
        (Real.one_le_exp_iff.mpr (mul_nonneg (lag_rate_pos hk).le (Nat.cast_nonneg i))))

theorem add_cost {V : (ℕ × ℕ) → X [×n]→L[ℝ] E}
    {f g : ℕ → X → ℕ → E} (hk : k ≠ 0)
    (he : ∀ s i x, f s x i = V (s,i) (fun _ => x) + g s x i)
    (h : V =O[selected l w b] fun z => w z.1 ^ N) (hg : OnWindow l w k n N b g) :
    OnWindow l w k n N b f := by
  obtain ⟨A,hA,h₁⟩ := selected_onWindow (f := fun s x i => V (s,i) (fun _ => x))
    (fun _ _ _ => rfl) h hk
  obtain ⟨B,hB,h₂⟩ := hg
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  filter_upwards [h₁,h₂] with s ha hb x i hi
  rw [he,add_mul,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (ha x i hi) (hb x i hi))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag
end
