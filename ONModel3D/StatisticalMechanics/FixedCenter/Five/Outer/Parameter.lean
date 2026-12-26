module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Statement

/-! Quadratic field strengths for the two costs with easy-plane exponent 567/467. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Outer


/-- The field for the first cost, and the fields and displacement threshold for the second. -/
def weak (t : ℝ) := t ^ (2/r)
def strong (t : ℝ) := t ^ (1.5524 : ℝ)
def fourth (t : ℝ) := t ^ (1.5524 * (2 + r) / 4)
def threshold (t : ℝ) := t ^ (0.0949 : ℝ)

variable {t : ℝ}

theorem weak_pos (h : 0 < t) : 0 < weak t := Real.rpow_pos_of_pos h _
theorem strong_pos (h : 0 < t) : 0 < strong t := Real.rpow_pos_of_pos h _
theorem fourth_pos (h : 0 < t) : 0 < fourth t := Real.rpow_pos_of_pos h _
theorem threshold_pos (h : 0 < t) : 0 < threshold t := Real.rpow_pos_of_pos h _

theorem weak_le (h : 0 < t) (ht : t ≤ 1) : weak t ≤ 1 :=
  Real.rpow_le_one h.le ht (by norm_num [r])
theorem strong_le (h : 0 < t) (ht : t ≤ 1) : strong t ≤ 1 :=
  Real.rpow_le_one h.le ht (by norm_num)
theorem fourth_le (h : 0 < t) (ht : t ≤ 1) : fourth t ≤ 1 :=
  Real.rpow_le_one h.le ht (by norm_num [r])

theorem weak_power (h : 0 < t) : weak t ^ r = t^2 := by
  rw [weak,← Real.rpow_mul h.le,div_mul_cancel₀ _ (by norm_num [r] : r ≠ 0),Real.rpow_two]

theorem weak_scale (h : 0 < t) (ht : t ≤ 1) : t^2 ≤ weak t * t^(0.3527 : ℝ) := by
  rw [weak,← Real.rpow_add h,← Real.rpow_two]
  exact Real.rpow_le_rpow_of_exponent_ge h ht (by norm_num [r])

theorem strong_scale (h : 0 < t) : t^2 = strong t * t^(0.4476 : ℝ) := by
  rw [strong,← Real.rpow_add h,← Real.rpow_two]
  norm_num

theorem fourth_power (h : 0 < t) :
    fourth t ^ (4*r/(2+r)) = strong t ^ r := by
  rw [fourth,strong,← Real.rpow_mul h.le,← Real.rpow_mul h.le]
  norm_num [r]

theorem strong_square (h : 0 < t) (ht : t ≤ 1) : t^2 ≤ strong t ^ r := by
  rw [strong,← Real.rpow_mul h.le,← Real.rpow_two]
  exact Real.rpow_le_rpow_of_exponent_ge h ht (by norm_num [r])

theorem fourth_scale (h : 0 < t) (ht : t ≤ 1) :
    strong t ^ r ≤ fourth t * (threshold t)^2 * t^(0.4476 : ℝ) := by
  rw [strong,fourth,threshold,← Real.rpow_mul h.le,← Real.rpow_mul_natCast h.le,
    ← Real.rpow_add h,← Real.rpow_add h]
  exact Real.rpow_le_rpow_of_exponent_ge h ht (by norm_num [r])

theorem threshold_scale (h : 0 < t) :
    threshold t * t^(0.3527 : ℝ) = t^(0.4476 : ℝ) := by
  rw [threshold,← Real.rpow_add h]
  norm_num

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Outer
end
