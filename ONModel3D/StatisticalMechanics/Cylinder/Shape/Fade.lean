module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Thermodynamics
import Mathlib.Tactic

/-! The value and its first derivative at the large scaled field decay exponentially in the square root of the mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open Real Filter Set
open scoped Topology

variable {s u v t : ℝ} {r : ℕ}

def amplitude := 1 + ∑' k : Mode, envelope k

theorem exp_fade (hr : 0 < r) (t : ℝ) :
    Real.exp (-(r:ℝ) * √t) ≤ fade t := by
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (by linarith only [hr']) (Real.sqrt_nonneg _))

theorem thermal_bound (hr : 0 < r) (ht : 1 ≤ t) :
    |thermal r t| ≤ 4 * amplitude * fade t := by
  have hn := zero_le_one.trans ht
  have hz := (log_decay (by exact_mod_cast hr : (1:ℝ) ≤ r) (Real.one_le_sqrt.mpr ht)).trans
    (mul_le_mul_of_nonneg_left (exp_fade hr t) zero_le_two)
  have hk := (norm_tsum_le_tsum_norm (summable_shifted hr hn).norm).trans
    ((summable_shifted hr hn).norm.tsum_le_tsum (shifted_decay hr hn)
      (summable_envelope.mul_left (2 * fade t)))
  rw [tsum_mul_left, Real.norm_eq_abs] at hk
  rw [Real.norm_eq_abs] at hz
  unfold thermal
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_neg, abs_of_pos zero_lt_two, amplitude]
  linarith only [hk,hz]

theorem slope_bound (hr : 0 < r) (ht : 1 ≤ t) :
    |slope r t| ≤ 2 * r * amplitude * fade t := by
  have hp := zero_lt_one.trans_le ht
  have hz := (response_exp (by exact_mod_cast hr : (1:ℝ) ≤ r) (Real.one_le_sqrt.mpr ht)).trans
    (mul_le_mul_of_nonneg_left (exp_fade hr t) (by positivity))
  have hk := (summable_response hr hp.le).tsum_le_tsum (response_decay hr hp.le)
    (summable_envelope.mul_left (2 * r * fade t))
  rw [tsum_mul_left] at hk
  have hs : 0 ≤ ∑' k : Mode, response r (square k t) :=
    tsum_nonneg fun k => response_nonneg (Nat.cast_pos.mpr hr) (square_pos hp.le k)
  rw [slope, abs_neg, abs_of_nonneg (add_nonneg (response_nonneg (Nat.cast_pos.mpr hr) hp) hs),
    amplitude]
  linarith only [hk,hz]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
