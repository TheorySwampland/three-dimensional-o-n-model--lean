module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Young
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Exponents for the heat estimate with first and second cost rates
`0.3527` and `0.4476`. The retained slope moment is `1.9999`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat

variable {t C D R U J : ℝ}

theorem young_rate (ht : 0 < t) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    v * u ≤ t ^ (-0.04745 : ℝ) * v ^ 2 + t ^ (0.047445255 : ℝ) * u ^ (1.9999 : ℝ) := by
  have h := young (Real.rpow_pos_of_pos ht (-0.04745)) (ℓ := 1.9999)
    (by norm_num) (by norm_num) hu hv hv'
  rwa [← Real.rpow_mul ht.le, show (-0.04745 : ℝ) * (1 - 1.9999) = 0.047445255 by norm_num] at h

theorem penalty_eq (ht : 0 < t) :
    (t ^ (-0.04745 : ℝ)) ^ (1 - 1.9999 : ℝ) = t ^ (0.047445255 : ℝ) := by
  rw [← Real.rpow_mul ht.le]
  norm_num

theorem penalty_cost_eq (ht : 0 < t) :
    t ^ (-0.04745 : ℝ) * t ^ (0.4476 : ℝ) = t ^ (0.40015 : ℝ) := by
  rw [← Real.rpow_add ht]
  norm_num

theorem penalty_slope_eq (ht : 0 < t) :
    t ^ (0.047445255 : ℝ) * t ^ (0.3527 : ℝ) = t ^ (0.400145255 : ℝ) := by
  rw [← Real.rpow_add ht]
  norm_num

theorem scale_cost_eq (ht : 0 < t) :
    (t ^ (0.023725 : ℝ))⁻¹ ^ 2 * t ^ (0.4476 : ℝ) = t ^ (0.40015 : ℝ) := by
  rw [← Real.rpow_neg ht.le, ← Real.rpow_mul_natCast ht.le, ← Real.rpow_add ht]
  norm_num

theorem threshold_cost_eq (ht : 0 < t) :
    (t ^ (0.023735 : ℝ))⁻¹ ^ 2 * t ^ (0.4476 : ℝ) = t ^ (0.40013 : ℝ) := by
  rw [← Real.rpow_neg ht.le, ← Real.rpow_mul_natCast ht.le, ← Real.rpow_add ht]
  norm_num

/-- Budget before absorbing logarithms. Here `U` is a second cost, `J` is the
sum of the two marginal charges, and the constants may include the volume. -/
theorem rate_bound (ht : 0 < t) (ht' : t ≤ 1)
    (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hu : U ≤ C * t ^ (0.4476 : ℝ))
    (hj : J ≤ t ^ (0.047445255 : ℝ) * (D * t ^ (0.3527 : ℝ)) + R * t ^ (0.49 : ℝ)) :
    2 * t ^ (-0.04745 : ℝ) * U + J ≤
      (2 * C + D + R) * t ^ (0.400145255 : ℝ) := by
  have h1 := mul_le_mul_of_nonneg_left hu (Real.rpow_pos_of_pos ht (-0.04745)).le
  rw [mul_left_comm (t ^ (-0.04745 : ℝ)) C, penalty_cost_eq ht] at h1
  rw [mul_left_comm (t ^ (0.047445255 : ℝ)) D, penalty_slope_eq ht] at hj
  have h2 := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge ht ht'
      (show (0.400145255 : ℝ) ≤ 0.40015 by norm_num)) hC
  have h3 := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge ht ht'
      (show (0.400145255 : ℝ) ≤ 0.49 by norm_num)) hR
  linarith only [h1, h2, h3, hj]

/-- The same budget when the marginal slope estimate has already been summed. -/
theorem rate_of_charges {e : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (he : e ≤ 0.40015)
    (hC : 0 ≤ C) (hu : U ≤ C * t ^ (0.4476 : ℝ)) (hj : J ≤ D * t ^ e) :
    2 * t ^ (-0.04745 : ℝ) * U + J ≤ (2 * C + D) * t ^ e := by
  have h1 := mul_le_mul_of_nonneg_left hu (Real.rpow_pos_of_pos ht (-0.04745)).le
  rw [mul_left_comm (t ^ (-0.04745 : ℝ)) C, penalty_cost_eq ht] at h1
  have h2 := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge ht ht' he) hC
  linarith only [h1, h2, hj]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat
end
