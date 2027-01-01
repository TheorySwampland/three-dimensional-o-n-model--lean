module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Smear.Budget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! There is enough Gaussian decay to absorb a growing probe of
size exp(L²/4) and any fixed budget. The residual bound is uniform
in both probe vectors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Smear

open Filter MeasureTheory Set
open Complex (I)
open Real (exp)
open scoped Topology Real ComplexConjugate

variable {n : ℕ} {z w : ℂ} {s t L : ℝ}

theorem absorb (M : ℝ) : ∀ᶠ L : ℝ in atTop, 0 ≤ L ∧
    M * exp (-(3/16)*L^2) ≤ exp (-(L^2)/8) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (16*M)] with L hL hm
  have he : M ≤ exp (L^2/16) := by
    nlinarith only [hm,hL,Real.add_one_le_exp (L^2/16)]
  refine ⟨zero_le_one.trans hL,(mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans_eq ?_⟩
  rw [← Real.exp_add]
  congr 1
  ring

theorem growth {Z : ℝ} (hZ : Z ≤ exp (L^2/4)) :
    exp (-(7/16)*L^2) * Z ≤ exp (-(3/16)*L^2) := by
  refine (mul_le_mul_of_nonneg_left hZ (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

theorem remainder (L : ℝ) : exp (-(L^2)) ≤ exp (-(3/16)*L^2) :=
  Real.exp_le_exp.mpr (by linarith only [sq_nonneg L])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Smear
end
