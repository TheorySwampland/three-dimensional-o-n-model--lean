module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Variance.Scale

/-! The choice of the price and of the threshold is admissible when `u` is small,
research/critical-state/work/moderate.md, section 五. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Variance

variable {u M s h r K : ℝ}

theorem field_eq (hM : 0 < M) (hh : u ^ 23 = h * M) :
    h = pace u M * price u M := by
  unfold pace price
  field_simp
  linarith

theorem field_le (hu : 0 < u) (hM : 0 < M) (hl : u ^ 2 ≤ 4 * M) (hh : u ^ 23 = h * M) :
    h ≤ 4 * u ^ 21 := by
  refine le_of_mul_le_mul_right ?_ hM
  rw [← hh]
  nlinarith [mul_le_mul_of_nonneg_left hl (pow_pos hu 21).le]

theorem pace_pos (hu : 0 < u) (hM : 0 < M) : 0 < pace u M := by unfold pace; positivity

theorem pace_le (hu : 0 < u) (hu1 : u ≤ 1) (h1 : M ≤ 1) : pace u M ≤ 1 :=
  (mul_le_mul h1 (pow_le_one₀ hu.le hu1) (by positivity) zero_le_one).trans_eq (one_mul 1)

theorem price_half (hu : 0 < u) (hu1 : u ≤ 1/32) (hM : 0 < M) (hl : u ^ 2 ≤ 4 * M) :
    price u M ≤ 1/2 := by
  have h := price_le hM hl hu
  have h2 : u ^ 11 ≤ u := pow_le_of_le_one hu.le (by linarith) (by norm_num)
  linarith

theorem sum_le (hu : 0 < u) (hu1 : u ≤ 1) (hM : 0 < M) (hl : u ^ 2 ≤ 4 * M)
    (hh : u ^ 23 = h * M) (hs : s ≤ u ^ 19) : h + s ≤ 5 * u ^ 19 := by
  have h1 := field_le hu hM hl hh
  have h2 : u ^ 21 ≤ u ^ 19 := pow_le_pow_of_le_one hu.le hu1 (by norm_num)
  linarith

theorem sum_small (hu : 0 < u) (hu1 : u ≤ 1) (hM : 0 < M) (hl : u ^ 2 ≤ 4 * M)
    (hh : u ^ 23 = h * M) (hs : s ≤ u ^ 19) (hK : 0 < K) (hK' : 160 * K * u ≤ 1) :
    8 * (K * (h + s)) ≤ M := by
  have h1 := sum_le hu hu1 hM hl hh hs
  have h2 : u ^ 19 ≤ u ^ 3 := pow_le_pow_of_le_one hu.le hu1 (by norm_num)
  have h3 : u ^ 3 ≤ 4 * M * u := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right hl hu.le
  calc 8 * (K * (h + s)) ≤ 8 * (K * (5 * (4 * M * u))) := by gcongr; linarith
    _ = M * (160 * K * u) := by ring
    _ ≤ M * 1 := by gcongr
    _ = M := mul_one M

theorem threshold_le (hu : 0 < u) (hu1 : u ≤ 1/32) (hM : 0 < M) (hl : u ^ 2 ≤ 4 * M) :
    pace u M ^ (1/3 : ℝ) ≤ M / 2 := by
  have h1 : pace u M ≤ (M / 2) ^ 3 := by
    have h2 : u ^ 4 ≤ 16 * M ^ 2 := by nlinarith [pow_le_pow_left₀ (by positivity) hl 2]
    have h3 : u ^ 4 ≤ (1/32) ^ 4 := pow_le_pow_left₀ hu.le hu1 4
    have h4 : u ^ 8 ≤ (1/32) ^ 4 * (16 * M ^ 2) := by
      calc u ^ 8 = u ^ 4 * u ^ 4 := by ring
        _ ≤ _ := by gcongr
    unfold pace
    nlinarith [mul_le_mul_of_nonneg_left h4 hM.le, pow_pos hM 3]
  calc pace u M ^ (1/3 : ℝ) ≤ ((M / 2) ^ 3) ^ (1/3 : ℝ) :=
        Real.rpow_le_rpow (pace_pos hu hM).le h1 (by norm_num)
    _ = M / 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num

/-- The condition of the tail estimate. -/
theorem tail_small (hu : 0 < u) (hu1 : u ≤ 1) (hM : 0 < M) (hl : u ^ 2 ≤ 4 * M)
    (hp : price u M ≤ 1) (hr : 80000 * 4 ^ 6 * u ≤ r ^ 4) :
    price u M * Real.log (2 / price u M) ^ 2 ≤ (r * M) ^ 4 := by
  have h1 : price u M ^ (99/100 : ℝ) =
      M ^ 4 * (M ^ (-(598/100) : ℝ) * u ^ (1485/100 : ℝ)) := by
    rw [price_rpow hu hM, ← Real.rpow_natCast M 4, ← mul_assoc, ← Real.rpow_add hM]
    norm_num
    ring
  have h2 : M ^ (-(598/100) : ℝ) * u ^ (1485/100 : ℝ) ≤ 4 ^ 6 * u := by
    refine (shift_power hu hl (by norm_num) _).trans ?_
    have h3 : (4:ℝ) ^ (-(-(598/100)) : ℝ) ≤ 4 ^ (6:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h4 : u ^ (2 * -(598/100) + 1485/100 : ℝ) ≤ u ^ (1:ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hu hu1 (by norm_num)
    rw [Real.rpow_one] at h4
    have h5 : (4:ℝ) ^ (6:ℝ) = 4 ^ 6 := by norm_num
    rw [h5] at h3
    gcongr
  calc _ ≤ 80000 * price u M ^ (99/100 : ℝ) := price_log_le hu hM hp
    _ ≤ 80000 * (M ^ 4 * (4 ^ 6 * u)) := by rw [h1]; gcongr
    _ = M ^ 4 * (80000 * 4 ^ 6 * u) := by ring
    _ ≤ M ^ 4 * r ^ 4 := by gcongr
    _ = _ := by ring

theorem cap_ge (hu : 0 < u) (hM : 0 < M) : 2 * M ≤ cap u M :=
  le_add_of_nonneg_right (Real.rpow_nonneg (price_pos hu hM).le _)

theorem cap_le (hu : 0 < u) (hM : 0 < M) (h1 : M ≤ 1) (hp : price u M ≤ 1) : cap u M ≤ 3 := by
  have := Real.rpow_le_one (price_pos hu hM).le hp (by norm_num : (0:ℝ) ≤ 1/12)
  unfold cap
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Variance
end
