module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual.Budget
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Power bookkeeping for the rescaled sweep, including the cost
of a normalized shift primitive. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual

open Filter Meet

variable {I : Type} {f : Filter I} {y : I → ℝ} {z : ℝ}

theorem cancel (hz : 0 < z) (n u : ℕ) :
    |(z^n)⁻¹| * z^(-(u:ℝ)) = z^(-((n+u:ℕ):ℝ)) := by
  rw [abs_of_pos (inv_pos.mpr (pow_pos hz n)),Nat.cast_add,neg_add,
    Real.rpow_add hz,Real.rpow_neg hz.le (n:ℝ),Real.rpow_natCast]

theorem rescale (hy : PositiveScale f y) (n : ℕ) (C : ℝ) :
    ∀ᶠ i in f, |(y i^n)⁻¹| * (C*y i^(n+3)) ≤ y i^2 := by
  filter_upwards [hy.pos,absorb_nat hy (show 2 < 3 by decide) C] with i hp hc
  rw [abs_of_pos (inv_pos.mpr (pow_pos hp n)),pow_add,mul_left_comm C,
    inv_mul_cancel_left₀ (pow_pos hp n).ne']
  exact hc

theorem two_le (hz : 0 < z) (hu : z ≤ 1) :
    z^2 ≤ z^((3:ℝ)/2) := by
  rw [← Real.rpow_natCast z 2]
  exact Real.rpow_le_rpow_of_exponent_ge hz hu (by norm_num)

theorem raise (hz : 0 < z) (hu : z ≤ 1) (n j : ℕ) (hj : n+3 ≤ j)
    (C : ℝ) (hC : 0 ≤ C) :
    C*z^j + 2*z^(n+3) ≤ (C+2)*z^(n+3) := by
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hz.le hu hj) hC) le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual
end
