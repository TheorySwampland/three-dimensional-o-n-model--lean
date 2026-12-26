module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Schedule.Parameter

/-! Arithmetic of the two cutoffs, the Young factor and the first truncation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Schedule

open Filter
open scoped Topology

variable {t : ℝ}

theorem width_sq_le (ht : 0 < t) (ht' : t ≤ 1) :
    width t ^ 2 ≤ factor t ^ (1-1.9999:ℝ) := by
  rw [width,factor,← Real.rpow_mul_natCast ht.le,← Real.rpow_mul ht.le]
  exact Real.rpow_le_rpow_of_exponent_ge ht ht' (by norm_num)

theorem cutoff_le_factor (ht : 0 < t) (ht' : t ≤ 1) :
    cutoff t ^ (1.9999:ℝ) ≤ factor t ^ (1-1.9999:ℝ) := by
  rw [cutoff,factor,← Real.rpow_mul ht.le,← Real.rpow_mul ht.le]
  exact Real.rpow_le_rpow_of_exponent_ge ht ht' (by norm_num)

theorem factor_scale (ht : 0 < t) (ht' : t ≤ 1) : factor t * cutoff t^2 ≤ 1 := by
  rw [factor,cutoff,← Real.rpow_mul_natCast ht.le,← Real.rpow_add ht]
  exact Real.rpow_le_one ht.le ht' (by norm_num)

theorem scale_rate (ht : 0 < t) :
    t^(0.4476:ℝ) = cutoff t^2 * t^(0.40013:ℝ) := by
  rw [cutoff,← Real.rpow_mul_natCast ht.le,← Real.rpow_add ht]
  norm_num

theorem ratio (ht : 0 < t) : cutoff t / width t = t^(0.00001:ℝ) := by
  rw [cutoff,width,← Real.rpow_sub ht]
  norm_num

theorem copies_upper (ht : 0 < t) (ht' : t ≤ 1) :
    (copies t : ℝ) ≤ 2*t^(-0.00001:ℝ) := by
  have hh : 1 ≤ t^(-0.00001:ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge ht ht' (by norm_num : (-0.00001:ℝ) ≤ 0)
  have hc := Nat.ceil_lt_add_one (zero_le_one.trans hh)
  unfold copies
  linarith

theorem copies_lower (t : ℝ) : t^(-0.00001:ℝ) ≤ (copies t:ℝ) := Nat.le_ceil _

theorem root_lower (ht : 0 < t) : t^(-0.000005:ℝ) ≤ √(copies t:ℝ) := by
  rw [Real.le_sqrt (Real.rpow_pos_of_pos ht _).le (Nat.cast_nonneg _),← Real.rpow_mul_natCast ht.le]
  simpa only [show (-0.000005:ℝ) * ((2:ℕ):ℝ) = -0.00001 by norm_num] using copies_lower t

theorem copies_ratio (ht : 0 < t) (ht' : t ≤ 1) :
    (copies t:ℝ) * (cutoff t / width t)^2 ≤ 2 * t^(0.00001:ℝ) := by
  rw [ratio ht]
  refine (mul_le_mul_of_nonneg_right (copies_upper ht ht') (sq_nonneg _)).trans_eq ?_
  rw [mul_assoc,← Real.rpow_mul_natCast ht.le,← Real.rpow_add ht]
  norm_num

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Schedule
end
