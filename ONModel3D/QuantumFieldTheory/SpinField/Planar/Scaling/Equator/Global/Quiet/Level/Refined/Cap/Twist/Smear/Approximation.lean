module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Smear.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Smear.Absorb
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The complete averages agree after a shift. Comparing the two
tails and the quarter approximation bounds the truncated averages
with only their common budget. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Smear

open Filter MeasureTheory Set
open Complex (I)
open Real (exp)
open scoped Topology Real ComplexConjugate

variable {n : ℕ} {z w : ℂ} {s t L : ℝ}
open UniqueCFT.Modular
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : StandardSubspace H} {x y v : H}

theorem approximation (hL : 0 ≤ L) (hw : w = z ∨ w = z+height ∨ w = z-height)
    (he : whole S n z y = whole S n w x)
    (hx : ‖x‖ ≤ exp (L^2/4)) (hy : ‖y-v‖ ≤ exp (-(L^2))) :
    ‖cut S n z L v - cut S n w L x‖ ≤
      budget n z * (‖v‖ + 2) * exp (-(3/16)*L^2) := by
  let e := exp (-(3/16)*L^2)
  have h₁ : ‖cut S n z L v - whole S n z v‖ ≤ budget n z * (e*‖v‖) := by
    rw [norm_sub_rev]
    have hu : exp (-(7/16)*L^2) ≤ e := Real.exp_le_exp.mpr (by linarith only [sq_nonneg L])
    exact (tail S n z hL v).trans (mul_le_mul (mass_le n (.inl rfl))
      (mul_le_mul_of_nonneg_right hu (norm_nonneg _))
      (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) (zero_le_one.trans (budget_one ..)))
  have h₂ : ‖whole S n z v - whole S n w x‖ ≤ budget n z * e := by
    rw [← he,norm_sub_rev]
    exact (whole_sub S n z y v).trans (mul_le_mul (mass_le n (.inl rfl))
      (hy.trans (remainder L)) (norm_nonneg _) (zero_le_one.trans (budget_one ..)))
  have h₃ : ‖whole S n w x - cut S n w L x‖ ≤ budget n z * e :=
    (tail S n w hL x).trans (mul_le_mul (mass_le n hw) (growth hx)
      (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) (zero_le_one.trans (budget_one ..)))
  refine (norm_sub_le_norm_sub_add_norm_sub _ (whole S n z v) _).trans ?_
  refine (add_le_add h₁ ((norm_sub_le_norm_sub_add_norm_sub _ (whole S n w x) _).trans
    (add_le_add h₂ h₃))).trans_eq ?_
  unfold e
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Smear
end
