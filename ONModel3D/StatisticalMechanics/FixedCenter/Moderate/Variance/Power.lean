module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The powers in the variance estimate, research/critical-state/work/moderate.md,
section 五. The magnetization `M` lies between a quarter of `u ^ 2` and one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Variance

variable {u M : ℝ}

/-- The probability of a coin. -/
def price (u M : ℝ) : ℝ := u ^ 15 / M ^ 2

/-- The ratio of the field to the price. -/
def pace (u M : ℝ) : ℝ := M * u ^ 8

/-- The level above which the predicted magnetization is a rare event. -/
def cap (u M : ℝ) : ℝ := 2 * M + price u M ^ (1/12 : ℝ)

/-- The size of the variance. -/
def gauge (u M : ℝ) : ℝ := u ^ 8 * (1 + (M / u) ^ 2)

theorem gauge_eq (hu : 0 < u) : gauge u M = u ^ 8 + M ^ 2 * u ^ 6 := by
  unfold gauge
  field_simp

theorem gauge_nonneg (u M : ℝ) : 0 ≤ gauge u M := by unfold gauge; positivity

theorem pow_le_gauge (hu : 0 < u) : u ^ 8 ≤ gauge u M := by
  rw [gauge_eq hu]
  exact le_add_of_nonneg_right (by positivity)

theorem price_pos (hu : 0 < u) (hM : 0 < M) : 0 < price u M := by unfold price; positivity

theorem price_rpow (hu : 0 < u) (hM : 0 < M) (x : ℝ) :
    price u M ^ x = u ^ (15 * x) * M ^ (-(2 * x)) := by
  rw [price, Real.div_rpow (by positivity) (by positivity), ← Real.rpow_natCast u,
    ← Real.rpow_natCast M, ← Real.rpow_mul hu.le, ← Real.rpow_mul hM.le, Real.rpow_neg hM.le,
    div_eq_mul_inv]
  norm_num

theorem price_le (hM : 0 < M) (hl : u ^ 2 ≤ 4 * M) (hu : 0 < u) :
    price u M ≤ 16 * u ^ 11 := by
  rw [price, div_le_iff₀ (by positivity)]
  have h : (u ^ 2) ^ 2 ≤ (4 * M) ^ 2 := pow_le_pow_left₀ (by positivity) hl 2
  nlinarith [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ u ^ 11)]

theorem le_price (hu : 0 < u) (hM : 0 < M) (h1 : M ≤ 1) : u ^ 15 ≤ price u M :=
  le_div_self (by positivity) (by positivity) (pow_le_one₀ hM.le h1)

/-- Negative powers of the magnetization. -/
theorem shift_power (hu : 0 < u) (hl : u ^ 2 ≤ 4 * M) {x : ℝ} (hx : x ≤ 0) (y : ℝ) :
    M ^ x * u ^ y ≤ 4 ^ (-x) * u ^ (2 * x + y) := by
  have h1 : M ^ x ≤ (u ^ 2 / 4) ^ x :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) hx
  have h2 : (u ^ 2 / 4) ^ x = 4 ^ (-x) * u ^ (2 * x) := by
    rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num),
      Real.rpow_mul hu.le, div_eq_inv_mul]
    norm_num
  calc M ^ x * u ^ y ≤ (4 ^ (-x) * u ^ (2 * x)) * u ^ y := by
        rw [← h2]; gcongr
    _ = 4 ^ (-x) * u ^ (2 * x + y) := by rw [mul_assoc, ← Real.rpow_add hu]

theorem low_power (hu : 0 < u) (hu1 : u ≤ 1) (hl : u ^ 2 ≤ 4 * M) {x y : ℝ}
    (hx : x ≤ 0) (hxy : 8 ≤ 2 * x + y) : M ^ x * u ^ y ≤ 4 ^ (-x) * u ^ 8 :=
  calc _ ≤ 4 ^ (-x) * u ^ (2 * x + y) := shift_power hu hl hx y
    _ ≤ 4 ^ (-x) * u ^ (8 : ℝ) := by
        gcongr 4 ^ (-x) * ?_
        exact Real.rpow_le_rpow_of_exponent_ge hu hu1 hxy
    _ = 4 ^ (-x) * u ^ 8 := by norm_num

/-- Positive powers of the magnetization. -/
theorem high_power (hu : 0 < u) (hu1 : u ≤ 1) (hM : 0 < M) {x y : ℝ}
    (hx : 0 ≤ x) (hx2 : x ≤ 2) (hxy : 8 ≤ x + y) : M ^ x * u ^ y ≤ gauge u M := by
  rw [gauge_eq hu]
  rcases le_total M u with h | h
  · calc M ^ x * u ^ y ≤ u ^ x * u ^ y := by gcongr
      _ = u ^ (x + y) := (Real.rpow_add hu _ _).symm
      _ ≤ u ^ (8 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hu hu1 hxy
      _ = u ^ 8 := by norm_num
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · have h1 : M ^ x = M ^ 2 * M ^ (x - 2) := by
      rw [← Real.rpow_natCast M 2, ← Real.rpow_add hM]
      norm_num
    calc M ^ x * u ^ y = M ^ 2 * M ^ (x - 2) * u ^ y := by rw [h1]
      _ ≤ M ^ 2 * u ^ (x - 2) * u ^ y := by
          gcongr M ^ 2 * ?_ * _
          exact Real.rpow_le_rpow_of_nonpos hu h (by linarith)
      _ = M ^ 2 * u ^ (x - 2 + y) := by rw [mul_assoc, ← Real.rpow_add hu]
      _ ≤ M ^ 2 * u ^ (6 : ℝ) := by
          gcongr M ^ 2 * ?_
          exact Real.rpow_le_rpow_of_exponent_ge hu hu1 (by linarith)
      _ = M ^ 2 * u ^ 6 := by norm_num
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

/-- The logarithm costs a small power. -/
theorem log_sq_le {p : ℝ} (hp : 0 < p) (h1 : p ≤ 1) :
    Real.log (2 / p) ^ 2 ≤ 80000 * p ^ (-(1/100) : ℝ) := by
  have h2 : 1 ≤ 2 / p := by rw [le_div_iff₀ hp]; linarith
  have h := Real.log_le_rpow_div (by positivity : 0 ≤ 2 / p) (by norm_num : (0:ℝ) < 1/200)
  have h3 : ((2 / p) ^ (1/200 : ℝ)) ^ 2 = 2 ^ (1/100 : ℝ) * p ^ (-(1/100) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.div_rpow (by norm_num) hp.le,
      Real.rpow_neg hp.le, div_eq_mul_inv]
    norm_num
  have h4 : (2:ℝ) ^ (1/100 : ℝ) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num) (by norm_num : (1/100:ℝ) ≤ 1)
  calc Real.log (2 / p) ^ 2 ≤ ((2 / p) ^ (1/200 : ℝ) / (1/200)) ^ 2 :=
        pow_le_pow_left₀ (Real.log_nonneg h2) h 2
    _ = 40000 * (2 ^ (1/100 : ℝ) * p ^ (-(1/100) : ℝ)) := by rw [div_pow, h3]; ring
    _ ≤ 40000 * (2 * p ^ (-(1/100) : ℝ)) := by gcongr
    _ = _ := by ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Variance
end
