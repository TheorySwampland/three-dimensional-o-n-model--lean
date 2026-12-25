module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Variance.Power

/-! Every term of the variance estimate is at most a multiple of the gauge,
research/critical-state/work/moderate.md, section 五, with the exponent `15/31`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Variance

variable {u M s h r : ℝ}

theorem price_log_le (hu : 0 < u) (hM : 0 < M) (hp : price u M ≤ 1) :
    price u M * Real.log (2 / price u M) ^ 2 ≤ 80000 * price u M ^ (99/100 : ℝ) := by
  have h := log_sq_le (price_pos hu hM) hp
  calc _ ≤ price u M * (80000 * price u M ^ (-(1/100) : ℝ)) := by
        gcongr
        exact (price_pos hu hM).le
    _ = 80000 * (price u M ^ (1:ℝ) * price u M ^ (-(1/100) : ℝ)) := by rw [Real.rpow_one]; ring
    _ = _ := by rw [← Real.rpow_add (price_pos hu hM)]; norm_num

/-- The cost of a reading at a typical prediction. -/
theorem plain_le (hu : 0 < u) (hu1 : u ≤ 1) (hM : 0 < M) :
    M * (4 * pace u M / M ^ 2 + pace u M) ≤ 5 * gauge u M := by
  have h2 : M * (4 * pace u M / M ^ 2 + pace u M) = 4 * u ^ 8 + M ^ 2 * u ^ 8 := by
    unfold pace; field_simp
  have h3 : u ^ 8 ≤ u ^ 6 := pow_le_pow_of_le_one hu.le hu1 (by norm_num)
  rw [h2, gauge_eq hu]
  nlinarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg M), pow_pos hu 6, pow_pos hu 8,
    mul_nonneg (sq_nonneg M) (pow_pos hu 6).le]

/-- The cost of a small prediction. -/
theorem small_le (hu : 0 < u) (hu1 : u ≤ 1) (hM : 0 < M) (hl : u ^ 2 ≤ 4 * M)
    (hp : price u M ≤ 1) (hr : 0 < r) :
    M * (pace u M ^ (1/3 : ℝ) * (price u M * (r * M) ^ (-(6 - 4 * (15/31)) : ℝ) *
      Real.log (2 / price u M) ^ 2)) ≤
        80000 * r ^ (-(6 - 4 * (15/31)) : ℝ) * 4 ^ (5 : ℝ) * gauge u M := by
  have h2 : pace u M ^ (1/3 : ℝ) = M ^ (1/3 : ℝ) * u ^ (8/3 : ℝ) := by
    rw [pace, Real.mul_rpow hM.le (by positivity), ← Real.rpow_natCast u, ← Real.rpow_mul hu.le]
    norm_num
  calc _ = pace u M ^ (1/3 : ℝ) * (r * M) ^ (-(6 - 4 * (15/31)) : ℝ) * M *
        (price u M * Real.log (2 / price u M) ^ 2) := by ring
    _ ≤ pace u M ^ (1/3 : ℝ) * (r * M) ^ (-(6 - 4 * (15/31)) : ℝ) * M *
        (80000 * price u M ^ (99/100 : ℝ)) := by
      have := price_log_le hu hM hp
      have : 0 ≤ pace u M := by unfold pace; positivity
      gcongr
    _ = 80000 * r ^ (-(6 - 4 * (15/31)) : ℝ) * ((M ^ (1/3 : ℝ) * M ^ (-(6 - 4 * (15/31)) : ℝ) *
        M ^ (1:ℝ) * M ^ (-(2 * (99/100)) : ℝ)) * (u ^ (8/3 : ℝ) * u ^ (15 * (99/100) : ℝ))) := by
      rw [h2, price_rpow hu hM, Real.mul_rpow hr.le hM.le, Real.rpow_one]; ring
    _ = 80000 * r ^ (-(6 - 4 * (15/31)) : ℝ) *
        (M ^ (1/3 + -(6 - 4 * (15/31)) + 1 + -(2 * (99/100)) : ℝ) *
          u ^ (8/3 + 15 * (99/100) : ℝ)) := by
      simp only [Real.rpow_add hM, Real.rpow_add hu]
    _ ≤ 80000 * r ^ (-(6 - 4 * (15/31)) : ℝ) * (4 ^ (5 : ℝ) * u ^ 8) := by
      gcongr 80000 * _ * ?_
      refine (low_power hu hu1 hl (by norm_num) (by norm_num)).trans ?_
      gcongr
      · norm_num
      · norm_num
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (pow_le_gauge hu) (by positivity)

/-- The cost of the mean defect. -/
theorem defect_le (hu : 0 < u) (hu1 : u ≤ 1) (hM : 0 < M) (hl : u ^ 2 ≤ 4 * M) :
    M * (cap u M * (price u M ^ (15/31 : ℝ) + u ^ (19/3 : ℝ))) ≤ 9 * gauge u M := by
  have e1 : M * (cap u M * (price u M ^ (15/31 : ℝ) + u ^ (19/3 : ℝ))) =
      2 * (M ^ (2 + -(2 * (15/31)) : ℝ) * u ^ (15 * (15/31) : ℝ)) +
      2 * (M ^ (2:ℝ) * u ^ (19/3 : ℝ)) +
      M ^ (1 + -(2 * (1/12)) + -(2 * (15/31)) : ℝ) * u ^ (15 * (1/12) + 15 * (15/31) : ℝ) +
      M ^ (1 + -(2 * (1/12)) : ℝ) * u ^ (15 * (1/12) + 19/3 : ℝ) := by
    simp only [Real.rpow_add hM, Real.rpow_add hu, cap, price_rpow hu hM, Real.rpow_one,
      Real.rpow_two]
    ring
  have h1 : M ^ (2 + -(2 * (15/31)) : ℝ) * u ^ (15 * (15/31) : ℝ) ≤ gauge u M :=
    high_power hu hu1 hM (by norm_num) (by norm_num) (by norm_num)
  have h2 : M ^ (2:ℝ) * u ^ (19/3 : ℝ) ≤ gauge u M :=
    high_power hu hu1 hM (by norm_num) (by norm_num) (by norm_num)
  have h3 : M ^ (1 + -(2 * (1/12)) + -(2 * (15/31)) : ℝ) * u ^ (15 * (1/12) + 15 * (15/31) : ℝ) ≤
      4 * gauge u M := by
    refine (low_power hu hu1 hl (by norm_num) (by norm_num)).trans ?_
    have h4 : (4:ℝ) ^ (-(1 + -(2 * (1/12)) + -(2 * (15/31))) : ℝ) ≤ 4 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (x := 4) (by norm_num)
        (by norm_num : (-(1 + -(2 * (1/12)) + -(2 * (15/31))) : ℝ) ≤ 1)
    have := pow_le_gauge (M := M) hu
    gcongr
  have h4 : M ^ (1 + -(2 * (1/12)) : ℝ) * u ^ (15 * (1/12) + 19/3 : ℝ) ≤ gauge u M :=
    high_power hu hu1 hM (by norm_num) (by norm_num) (by norm_num)
  rw [e1]
  linarith

/-- The cost of a large prediction. -/
theorem large_le (hu : 0 < u) (hu1 : u ≤ 1) (hM : 0 < M) (hl : u ^ 2 ≤ 4 * M)
    (hp : price u M ≤ 1) (hr : 0 < r) :
    M * (price u M * (r * cap u M) ^ (-(6 - 4 * (15/31)) : ℝ) *
      Real.log (2 / price u M) ^ 2) ≤
        80000 * r ^ (-(6 - 4 * (15/31)) : ℝ) * 4 * gauge u M := by
  have hP := price_pos hu hM
  have h2 : (r * cap u M) ^ (-(6 - 4 * (15/31)) : ℝ) ≤
      r ^ (-(6 - 4 * (15/31)) : ℝ) * price u M ^ (1/12 * (-(6 - 4 * (15/31))) : ℝ) := by
    rw [Real.rpow_mul hP.le, ← Real.mul_rpow hr.le (by positivity)]
    refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by norm_num)
    unfold cap
    gcongr
    exact le_add_of_nonneg_left (by positivity)
  calc _ = M * (r * cap u M) ^ (-(6 - 4 * (15/31)) : ℝ) *
        (price u M * Real.log (2 / price u M) ^ 2) := by ring
    _ ≤ M * (r ^ (-(6 - 4 * (15/31)) : ℝ) * price u M ^ (1/12 * (-(6 - 4 * (15/31))) : ℝ)) *
        (80000 * price u M ^ (99/100 : ℝ)) := by
      have := price_log_le hu hM hp
      gcongr
    _ = 80000 * r ^ (-(6 - 4 * (15/31)) : ℝ) *
        (M ^ (1 + -(2 * (1/12 * (-(6 - 4 * (15/31))))) + -(2 * (99/100)) : ℝ) *
          u ^ (15 * (1/12 * (-(6 - 4 * (15/31)))) + 15 * (99/100) : ℝ)) := by
      simp only [Real.rpow_add hM, Real.rpow_add hu, price_rpow hu hM, Real.rpow_one]
      ring
    _ ≤ 80000 * r ^ (-(6 - 4 * (15/31)) : ℝ) * (4 * gauge u M) := by
      gcongr 80000 * _ * ?_
      refine (low_power hu hu1 hl (by norm_num) (by norm_num)).trans ?_
      have h4 : (4:ℝ) ^ (-(1 + -(2 * (1/12 * (-(6 - 4 * (15/31))))) + -(2 * (99/100))) : ℝ) ≤ 4 := by
        simpa using Real.rpow_le_rpow_of_exponent_le (x := 4) (by norm_num)
          (by norm_num : (-(1 + -(2 * (1/12 * (-(6 - 4 * (15/31))))) + -(2 * (99/100))) : ℝ) ≤ 1)
      have := pow_le_gauge (M := M) hu
      gcongr
    _ = _ := by ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Variance
end
