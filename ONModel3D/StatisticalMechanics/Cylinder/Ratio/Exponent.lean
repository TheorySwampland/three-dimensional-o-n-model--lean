module

public import ONModel3D.StatisticalMechanics.Cylinder.Ratio.Scalar
public import ONModel3D.StatisticalMechanics.Cylinder.Ratio.Axes
import Mathlib.Tactic

/-! In the sum and difference coordinates the two variances of the opposite-layer law are reciprocal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Ratio

open Finset Filter MeasureTheory ProbabilityTheory FixedCenter Mehler Restriction Rotor
open scoped ComplexConjugate
open scoped Topology Matrix NNReal Real

variable {s t u v : ℝ}

theorem reciprocal (hs : 0 < s) (x y : ℝ) :
    relative s x * relative s⁻¹ y =
      Real.exp ((quadratic s 0 x - quadratic 1 0 x) +
        (quadratic s⁻¹ 0 y - quadratic 1 0 y)) := by
  have he : amp s * amp s⁻¹ = amp 1 * amp 1 :=
    amp_mul hs one_pos (by rw [mul_inv_cancel₀ hs.ne', mul_one])
  rw [relative, relative, phi_eq hs, phi_eq one_pos, phi_eq (inv_pos.mpr hs), phi_eq one_pos,
    div_mul_div_comm, mul_mul_mul_comm (amp s), mul_mul_mul_comm (amp 1), he,
    mul_div_mul_left _ _ (mul_pos (amp_pos one_pos) (amp_pos one_pos)).ne']
  rw [Real.exp_add, Real.exp_sub, Real.exp_sub, div_mul_div_comm]

theorem kernel_piece (hu : u ∈ Set.Ioo (0 : ℝ) 1) (x y : ℝ) :
    (phi (1 - u ^ 2) (u * x) y / phi 1 0 y) ^ 2 * (1 - u ^ 2) =
      Real.exp (2 * (quadratic (1 - u ^ 2) (u * x) y - quadratic 1 0 y)) := by
  have hc : (amp (1 - u ^ 2) / amp 1) ^ 2 * (1 - u ^ 2) = 1 := by
    rw [div_pow, amp_sq (var_pos hu), amp_sq one_pos]
    field_simp [(var_pos hu).ne']
  rw [phi_eq (var_pos hu), phi_eq one_pos, mul_div_mul_comm, mul_pow, mul_right_comm, hc,
    one_mul, ← Real.exp_sub, two_mul, Real.exp_add, sq]

theorem exponent (hu : u ∈ Set.Ioo (0 : ℝ) 1) (x y : ℝ) :
    let a := scale * x + scale * y
    let b := -(scale * x) + scale * y
    2 * (quadratic (1 - u ^ 2) (u * x) y - quadratic 1 0 y) =
      (quadratic (spread u) 0 a - quadratic 1 0 a) +
      (quadratic (spread u)⁻¹ 0 b - quadratic 1 0 b) := by
  have hp := add_pos zero_lt_one hu.1
  have hm := sub_pos.mpr hu.2
  simp only [quadratic, spread, sub_zero, ← mul_add,
    show -(scale * x) + scale * y = scale * (y - x) by ring,
    mul_pow, scale_sq, show 1 - u ^ 2 = (1 + u) * (1 - u) by ring]
  field_simp
  ring

theorem diagonal_entry (hu : u ∈ Set.Ioo (0 : ℝ) 1) (x y : ℝ) :
    (phi (1 - u ^ 2) (u * x) y / phi 1 0 y) ^ 2 * (1 - u ^ 2) =
      relative (spread u) (scale * x + scale * y) *
      relative (spread u)⁻¹ (-(scale * x) + scale * y) := by
  rw [kernel_piece hu, reciprocal (spread_pos hu), exponent hu]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Ratio
end
