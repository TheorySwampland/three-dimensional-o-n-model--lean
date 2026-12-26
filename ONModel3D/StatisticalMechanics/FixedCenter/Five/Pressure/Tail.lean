module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Pressure.Price

/-! Both tails of the prediction in one sweep. At the smallest allowed
magnetization, the lower tail contributes precisely the eighth power of the scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Pressure

open Moderate.Variance (gauge pace low_power pow_le_gauge)

variable {u M r : ℝ}

/-- The tail bound is applicable already at the lower of the two cutoffs. -/
theorem tail_small (hu : 0 < u) (hu1 : u ≤ 1) (hM : 0 < M) (h1 : M ≤ 1) (hl : u ^ 2 ≤ 4 * M)
    (hp : price u M ≤ 1) (hr : logCost * 4 ^ 6 * u ≤ r ^ 4) :
    price u M * Real.log (2 / price u M) ^ 2 ≤ (r * M) ^ 4 := by
  have hP := price_pos hu hM
  have h2 : M ^ 2 * price u M ^ (2 * e) ≤ u ^ 14 := by
    rw [mul_comm 2 e, Real.rpow_mul hP.le, Real.rpow_two, ← mul_pow]
    exact (pow_le_pow_left₀ (by positivity) (prediction_le hu hu1 hM h1) 2).trans_eq (by ring)
  have h3 : u ^ 14 ≤ (4 * M) ^ 6 * u := by
    calc
      _ ≤ u ^ 13 := pow_le_pow_of_le_one hu.le hu1 (by norm_num)
      _ = (u ^ 2) ^ 6 * u := by ring
      _ ≤ _ := by gcongr
  have := logCost_pos
  refine (log_le hP hp).trans (le_of_mul_le_mul_left ?_ (pow_pos hM 2))
  calc
    _ = logCost * (M ^ 2 * price u M ^ (2 * e)) := by ring
    _ ≤ logCost * ((4 * M) ^ 6 * u) := mul_le_mul_of_nonneg_left (h2.trans h3) this.le
    _ = M ^ 6 * (logCost * 4 ^ 6 * u) := by ring
    _ ≤ M ^ 6 * r ^ 4 := by gcongr
    _ = _ := by ring

/-- The constant used at both cutoffs. -/
def tailCost (r : ℝ) : ℝ := logCost * r ^ (-(6 - 4 * e)) * 4 ^ 5

theorem tailCost_pos (hr : 0 < r) : 0 < tailCost r := by
  have := logCost_pos
  unfold tailCost
  positivity

private theorem tail_power (hu : 0 < u) (hu1 : u ≤ 1) (hl : u ^ 2 ≤ 4 * M) (hr : 0 < r)
    {x y : ℝ} (hx : -5 ≤ x) (hx0 : x ≤ 0) (hxy : 8 ≤ 2 * x + y) :
    logCost * r ^ (-(6 - 4 * e)) * (M ^ x * u ^ y) ≤ tailCost r * gauge u M := by
  have := logCost_pos
  have h4 : (4:ℝ) ^ (-x) ≤ 4 ^ 5 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num; linarith)
  rw [tailCost, mul_assoc (logCost * _)]
  refine mul_le_mul_of_nonneg_left ((low_power hu hu1 hl hx0 hxy).trans ?_) (by positivity)
  exact mul_le_mul h4 (pow_le_gauge hu) (by positivity) (by positivity)

/-- Lower tail, paid at the threshold `(M u^8)^(1/3)`. -/
theorem small_le (hu : 0 < u) (hu1 : u ≤ 1) (hM : 0 < M) (hl : u ^ 2 ≤ 4 * M)
    (hp : price u M ≤ 1) (hr : 0 < r) :
    M * (pace u M ^ (1/3 : ℝ) * (price u M * (r * M) ^ (-(6 - 4 * e)) *
      Real.log (2 / price u M) ^ 2)) ≤ tailCost r * gauge u M := by
  have h2 : pace u M ^ (1/3 : ℝ) = M ^ (1/3 : ℝ) * u ^ (8/3 : ℝ) := by
    rw [pace, Real.mul_rpow hM.le (by positivity), ← Real.rpow_natCast u, ← Real.rpow_mul hu.le]
    norm_num
  calc
    _ = M * pace u M ^ (1/3 : ℝ) * (r * M) ^ (-(6 - 4 * e)) *
        (price u M * Real.log (2 / price u M) ^ 2) := by ring
    _ ≤ M * pace u M ^ (1/3 : ℝ) * (r * M) ^ (-(6 - 4 * e)) *
        (logCost * price u M ^ (2 * e)) := by
      have := Moderate.Variance.pace_pos hu hM
      exact mul_le_mul_of_nonneg_left (log_le (price_pos hu hM) hp) (by positivity)
    _ = logCost * r ^ (-(6 - 4 * e)) *
        (M ^ (1 + 1/3 + -(6 - 4 * e) + -(2 * (2 * e))) *
          u ^ (8/3 + 367/25 * (2 * e))) := by
      rw [h2, Real.mul_rpow hr.le hM.le, price_rpow hu hM]
      simp only [Real.rpow_add hM, Real.rpow_add hu, Real.rpow_one]
      ring
    _ ≤ _ := tail_power hu hu1 hl hr (by norm_num [e]) (by norm_num [e]) (by norm_num [e])

/-- Upper tail, using the term `u` of the cutoff `2M + u`. -/
theorem large_le (hu : 0 < u) (hu1 : u ≤ 1) (hM : 0 < M) (hl : u ^ 2 ≤ 4 * M)
    (hp : price u M ≤ 1) (hr : 0 < r) :
    M * (price u M * (r * cap u M) ^ (-(6 - 4 * e)) * Real.log (2 / price u M) ^ 2) ≤
      tailCost r * gauge u M := by
  have hP := price_pos hu hM
  have h2 : (r * cap u M) ^ (-(6 - 4 * e)) ≤ (r * u) ^ (-(6 - 4 * e)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity)
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity : 0 ≤ 2 * M)) hr.le)
      (by norm_num [e])
  calc
    _ = M * (r * cap u M) ^ (-(6 - 4 * e)) * (price u M * Real.log (2 / price u M) ^ 2) := by
      ring
    _ ≤ M * (r * u) ^ (-(6 - 4 * e)) * (logCost * price u M ^ (2 * e)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h2 hM.le) (log_le hP hp) (by positivity) (by positivity)
    _ = logCost * r ^ (-(6 - 4 * e)) *
        (M ^ (1 + -(2 * (2 * e))) * u ^ (-(6 - 4 * e) + 367/25 * (2 * e))) := by
      rw [Real.mul_rpow hr.le hu.le, price_rpow hu hM]
      simp only [Real.rpow_add hM, Real.rpow_add hu, Real.rpow_one]
      ring
    _ ≤ _ := tail_power hu hu1 hl hr (by norm_num [e]) (by norm_num [e]) (by norm_num [e])

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Pressure
end
