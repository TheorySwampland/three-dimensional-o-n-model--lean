module

public import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The three bounds for the squared mixed reading divided by the
longitudinal weight, combined with weights five, three and one,
uniform-phase-diagram/arm/rotation.md, (5). -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Response

variable {m n A K H M : ℝ}

theorem ratio_pow_le (hm : 0 < m) (hn : 0 < n) (hA : 0 < A) (hK : 0 < K) (hH : 0 < H) (hM : 0 < M)
    (h1 : H ≤ m * K) (h2 : A * n ≤ 2 * m * M) (h3 : m^4 ≤ A) (h4 : 2 * A * K ≤ M) :
    (H^2 / M)^9 ≤ (H / A)^5 * (K / n)^3 * K^4 := by
  have r1 : H^2 / M ≤ m * H / (2 * A) := by
    rw [div_le_div_iff₀ hM (by positivity)]
    have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * A)
    have h5 : 2 * A * H ≤ m * M := by nlinarith only [this, mul_le_mul_of_nonneg_left h4 hm.le]
    nlinarith only [mul_le_mul_of_nonneg_left h5 hH.le]
  have h0 : m^3 * n ≤ 2 * M := by
    have h6 : m * (m^3 * n) ≤ m * (2 * M) := by
      nlinarith only [mul_le_mul_of_nonneg_right h3 hn.le, h2]
    exact le_of_mul_le_mul_left h6 hm
  have hs : H^2 ≤ m^2 * K^2 := by
    have := pow_le_pow_left₀ hH.le h1 2
    rwa [mul_pow] at this
  have r2 : H^2 / M ≤ 2 * K^2 / (m * n) := by
    rw [div_le_div_iff₀ hM (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hs (mul_pos hm hn).le,
      mul_le_mul_of_nonneg_left h0 (sq_nonneg K)]
  have r3 : H^2 / M ≤ K / (2 * m^2) := by
    rw [div_le_div_iff₀ hM (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg m),
      mul_le_mul_of_nonneg_right h3 (sq_nonneg K), mul_le_mul_of_nonneg_left h4 hK.le]
  have hR : 0 ≤ H^2 / M := by positivity
  calc
    (H^2 / M)^9 = (H^2 / M)^5 * (H^2 / M)^3 * (H^2 / M) := by ring
    _ ≤ (m * H / (2 * A))^5 * (2 * K^2 / (m * n))^3 * (K / (2 * m^2)) := by gcongr
    _ = 1/8 * ((H / A)^5 * (K / n)^3 * K^4) := by
      field_simp
      ring
    _ ≤ _ := by
      have : 0 ≤ (H / A)^5 * (K / n)^3 * K^4 := by positivity
      linarith

/-- The weighted mean form with a scale `c = r^9` for the fourth power. -/
theorem ratio_le {r h : ℝ} (hr : 0 < r) (hh : 0 < h) (hm : 0 ≤ m) (hn : 0 ≤ n) (hA : 0 ≤ A)
    (hK : 0 ≤ K) (hH : 0 ≤ H) (h1 : H ≤ m * K) (h2 : A * n ≤ 2 * m * M)
    (h3 : m^4 ≤ A) (h4 : 2 * A * K ≤ M) (h5 : h * K ≤ n) :
    H^2 / M ≤ r * (5/9 * (H / A) + 3/9 * (K / n) + 1/9 * (K^4 / r^9)) := by
  have hb : 0 ≤ r * (5/9 * (H / A) + 3/9 * (K / n) + 1/9 * (K^4 / r^9)) := by positivity
  rcases hH.eq_or_lt with h0 | hH0
  · rw [← h0]
    rw [← h0] at hb
    simpa using hb
  have hmk : 0 < m * K := hH0.trans_le h1
  have hm0 : 0 < m := lt_of_le_of_ne hm fun h => by simp [← h] at hmk
  have hK0 : 0 < K := lt_of_le_of_ne hK fun h => by simp [← h] at hmk
  have hA0 : 0 < A := (pow_pos hm0 4).trans_le h3
  have hn0 : 0 < n := (mul_pos hh hK0).trans_le h5
  have hM0 : 0 < M := (by positivity : 0 < 2 * A * K).trans_le h4
  have h9 := ratio_pow_le hm0 hn0 hA0 hK0 hH0 hM0 h1 h2 h3 h4
  let x := H / A
  let y := K / n
  let z := K^4 / r^9
  have hx : 0 ≤ x := by positivity
  have hy : 0 ≤ y := by positivity
  have hz : 0 ≤ z := by positivity
  have hg := Real.geom_mean_le_arith_mean3_weighted (w₁ := 5/9) (w₂ := 3/9) (w₃ := 1/9)
    (by norm_num) (by norm_num) (by norm_num) hx hy hz (by norm_num)
  have hp : ((H^2 / M) / r)^9 ≤ (x^(5/9:ℝ) * y^(3/9:ℝ) * z^(1/9:ℝ))^9 := by
    have e1 (t : ℝ) (ht : 0 ≤ t) (k : ℕ) : (t^((k:ℝ)/9))^9 = t^k := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht, ← Real.rpow_natCast]
      congr 1
      push_cast
      ring
    have e2 := e1 x hx 5
    have e3 := e1 y hy 3
    have e4 := e1 z hz 1
    push_cast at e2 e3 e4
    rw [mul_pow, mul_pow, e2, e3, e4, div_pow, div_le_iff₀ (by positivity), pow_one]
    refine h9.trans_eq ?_
    simp only [x, y, z]
    field_simp
  have hl := (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp hp
  have := hl.trans hg
  rw [div_le_iff₀ hr] at this
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Response
