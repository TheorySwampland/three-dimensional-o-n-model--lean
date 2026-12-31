module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.Omission

/-! Bounding a deleted collection uses only its cardinality. Neither
the number of remaining factors nor the amount of their spatial
overlap enters the price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier

open Finset MeasureTheory
open scoped Classical

open Real (exp)
open Raw (Tilt)

namespace Letter

variable {Ω I : Type} [MeasurableSpace Ω]
    {a b c d C : ℝ} {S : Finset I} {f : I → Ω → ℝ}
    {s : Tilt Ω a b} {t : Tilt Ω c d}

structure Removed (s : Tilt Ω a b) (t : Tilt Ω c d)
    (S : Finset I) (f : I → Ω → ℝ) (C : ℝ) : Prop where
  price : ∀ i ∈ S, ∀ x, f i x ∈ Set.Icc (exp (-C)) (exp C)
  split : ∀ x, t.factor x = (∏ i ∈ S, f i x) * s.factor x

namespace Removed

variable (h : Removed s t S f C)

private theorem exp_prod (u : ℝ) (S : Finset I) :
    (∏ _ ∈ S, exp u) = exp (u*S.card) := by
  rw [prod_const,Real.exp_mul_natCast]

include h in
theorem upper (x : Ω) : t.factor x ≤ exp (C*S.card) * s.factor x := by
  rw [h.split,← exp_prod]
  exact mul_le_mul_of_nonneg_right (prod_le_prod₀
    (fun i hi => (Real.exp_pos _).le.trans (h.price i hi x).1)
    (fun i hi => (h.price i hi x).2)) (s.lower.le.trans (s.bounds x).1)

include h in
theorem lower (x : Ω) : s.factor x ≤ exp (C*S.card) * t.factor x := by
  rw [h.split,← mul_assoc]
  refine le_mul_of_one_le_left (s.lower.le.trans (s.bounds x).1) ?_
  have hn : exp (-C*S.card) ≤ ∏ i ∈ S, f i x := by
    rw [← exp_prod]
    exact prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) (fun i hi => (h.price i hi x).1)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hn (Real.exp_pos _).le)
  rw [← Real.exp_add,neg_mul,add_neg_cancel,Real.exp_zero]

end Removed

end Letter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier
end
