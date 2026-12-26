module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Variance.Small

/-! The one-sweep parameters of moderate.md, section 五, at the five-plane exponent.
With `e = 550/1101`, we have `(Q - 8)e = 22/3` and `1 - 2e = 1/1101`.
This last power absorbs the square of the logarithm in both tails. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Pressure

open Moderate.Variance (pace gauge gauge_eq)

variable {u M p : ℝ}

/-- The sampling probability when the field cost is `u ^ (567/25)`. -/
def price (u M : ℝ) : ℝ := u ^ (367/25 : ℝ) / M ^ 2

/-- The prediction cutoff for the upper tail. -/
def cap (u M : ℝ) : ℝ := 2 * M + u

/-- The prediction exponent. -/
def e : ℝ := 550/1101

/-- The cost of absorbing the logarithm. -/
def logCost : ℝ := 2 * 2202 ^ 2

theorem logCost_pos : 0 < logCost := by norm_num [logCost]

theorem price_pos (hu : 0 < u) (hM : 0 < M) : 0 < price u M := by
  unfold price
  positivity

theorem price_rpow (hu : 0 < u) (hM : 0 < M) (x : ℝ) :
    price u M ^ x = u ^ (367/25 * x) * M ^ (-(2 * x)) := by
  rw [price, Real.div_rpow (by positivity) (by positivity), ← Real.rpow_natCast M,
    ← Real.rpow_mul hu.le, ← Real.rpow_mul hM.le, Real.rpow_neg hM.le, div_eq_mul_inv]
  norm_num

theorem field_eq (hu : 0 < u) (hM : 0 < M) {h : ℝ} (hh : u ^ (567/25 : ℝ) = h * M) :
    h = pace u M * price u M := by
  have h1 : u ^ (567/25 : ℝ) = u ^ 8 * u ^ (367/25 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hu]
    norm_num
  unfold pace price
  rw [h1] at hh
  field_simp
  linarith

theorem price_half (hu : 0 < u) (hu1 : u ≤ 1/32) (hM : 0 < M) (hl : u ^ 2 ≤ 4 * M) :
    price u M ≤ 1/2 := by
  have h1 : u ^ (367/25 : ℝ) ≤ u ^ 5 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hu (by linarith) (by norm_num)
  have h2 := pow_le_pow_left₀ (by positivity) hl 2
  rw [price, div_le_iff₀ (by positivity)]
  calc
    _ ≤ u * (u ^ 2) ^ 2 := by convert h1 using 1; ring
    _ ≤ (1/32) * (4 * M) ^ 2 := by gcongr
    _ = _ := by ring

theorem price_lower (hu : 0 < u) (hu1 : u ≤ 1) (hM : 0 < M) (h1 : M ≤ 1) :
    u ^ (467/25 : ℝ) ≤ price u M :=
  (Real.rpow_le_rpow_of_exponent_ge hu hu1 (by norm_num : (367/25:ℝ) ≤ 467/25)).trans
    (le_div_self (by positivity) (by positivity) (pow_le_one₀ hM.le h1))

theorem log_le (hp : 0 < p) (hp1 : p ≤ 1) :
    p * Real.log (2 / p) ^ 2 ≤ logCost * p ^ (2 * e) := by
  have h1 : 1 ≤ 2 / p := by rw [le_div_iff₀ hp]; linarith
  have h2 := Real.log_le_rpow_div (by positivity : 0 ≤ 2 / p) (by norm_num : (0:ℝ) < 1/2202)
  have h3 : ((2 / p) ^ (1/2202 : ℝ)) ^ 2 = 2 ^ (1/1101 : ℝ) * p ^ (-(1/1101) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.div_rpow (by norm_num) hp.le,
      Real.rpow_neg hp.le, div_eq_mul_inv]
    norm_num
  have h4 : (2:ℝ) ^ (1/1101 : ℝ) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num)
      (by norm_num : (1/1101:ℝ) ≤ 1)
  have h5 : p ^ (2 * e) = p * p ^ (-(1/1101) : ℝ) := by
    rw [show 2 * e = 1 + -(1/1101) by norm_num [e], Real.rpow_add hp, Real.rpow_one]
  calc
    _ ≤ p * ((2 / p) ^ (1/2202 : ℝ) / (1/2202)) ^ 2 := by
      gcongr
      exact Real.log_nonneg h1
    _ = p * (2202 ^ 2 * (2 ^ (1/1101 : ℝ) * p ^ (-(1/1101) : ℝ))) := by
      rw [div_pow, h3]
      ring
    _ ≤ p * (2202 ^ 2 * (2 * p ^ (-(1/1101) : ℝ))) := by gcongr
    _ = _ := by rw [h5, logCost]; ring

/-- The prediction term after multiplying by the magnetization. -/
theorem prediction_le (hu : 0 < u) (hu1 : u ≤ 1) (hM : 0 < M) (h1 : M ≤ 1) :
    M * price u M ^ e ≤ u ^ 7 := by
  calc
    _ = M ^ (1 + -(2 * e)) * u ^ (367/25 * e) := by
      rw [price_rpow hu hM, Real.rpow_add hM, Real.rpow_one]
      ring
    _ ≤ u ^ (367/25 * e) :=
      mul_le_of_le_one_left (by positivity) (Real.rpow_le_one hM.le h1 (by norm_num [e]))
    _ ≤ u ^ 7 := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hu hu1 (by norm_num [e])

/-- A cutoff `2M + u` suffices since the remaining source error is at most of order
`u ^ 6`. -/
theorem defect_le (hu : 0 < u) (hu1 : u ≤ 1) (hM : 0 < M) (h1 : M ≤ 1) :
    M * (cap u M * (price u M ^ e + u ^ 6)) ≤ 4 * gauge u M := by
  calc
    _ = (2 * M + u) * (M * price u M ^ e + M * u ^ 6) := by rw [cap]; ring
    _ ≤ (2 * M + u) * (u ^ 7 + M * u ^ 6) := by gcongr; exact prediction_le hu hu1 hM h1
    _ ≤ _ := by
      rw [gauge_eq hu]
      linarith only [show 0 ≤ (M - u) ^ 2 * u ^ 6 by positivity, pow_pos hu 8,
        show 0 ≤ M ^ 2 * u ^ 6 by positivity]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Pressure
end
