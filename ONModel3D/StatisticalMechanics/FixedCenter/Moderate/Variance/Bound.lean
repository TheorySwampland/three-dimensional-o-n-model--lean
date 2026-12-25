module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Variance.Small

/-! The sum of all terms of the variance estimate, research/critical-state/work/moderate.md,
section 五. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Variance

/-- The constant in front of the gauge. -/
def factor (r Ct Ca Cp q K : ℝ) : ℝ :=
  5 + Ct * (80000 * r ^ (-(6 - 4 * (15/31)) : ℝ) * 4 ^ (5 : ℝ)) +
    9 * (200 * K ^ 2 + 34 * Ca + 8 * q ^ 2 * Cp) +
      6 * (Ct * (80000 * r ^ (-(6 - 4 * (15/31)) : ℝ) * 4))

theorem factor_pos {r Ct Ca Cp : ℝ} (q K : ℝ) (hr : 0 < r) (ht : 0 < Ct) (ha : 0 < Ca)
    (hp : 0 < Cp) : 0 < factor r Ct Ca Cp q K := by
  unfold factor
  positivity

variable {u M s h r Ct Ca Cp ε : ℝ} (q K : ℝ) (hu : 0 < u) (hu1 : u ≤ 1) (hM : 0 < M)
  (h1 : M ≤ 1) (hl : u ^ 2 ≤ 4 * M) (hh : u ^ 23 = h * M) (hh0 : 0 < h) (hs0 : 0 ≤ s)
  (hs : s ≤ u ^ 19) (hp : price u M ≤ 1)
include hu hu1 hM hl hh hh0 hs0 hs

theorem sum_sq_le : (h + s) ^ 2 ≤ 25 * u ^ (19/3 : ℝ) := by
  have h2 := sum_le hu hu1 hM hl hh hs
  have h3 : u ^ (38:ℝ) ≤ u ^ (19/3 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hu hu1 (by norm_num)
  have h4 : u ^ (38:ℝ) = u ^ 38 := by norm_num
  calc (h + s) ^ 2 ≤ (5 * u ^ 19) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
    _ = 25 * u ^ 38 := by ring
    _ ≤ _ := by rw [← h4]; gcongr

theorem source_le : s ^ (1/3 : ℝ) + h ^ 2 ≤ 17 * u ^ (19/3 : ℝ) := by
  have h2 : s ^ (1/3 : ℝ) ≤ u ^ (19/3 : ℝ) := by
    calc s ^ (1/3 : ℝ) ≤ (u ^ 19) ^ (1/3 : ℝ) := Real.rpow_le_rpow hs0 hs (by norm_num)
      _ = u ^ (19/3 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le]
        norm_num
  have h3 : u ^ (42:ℝ) ≤ u ^ (19/3 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hu hu1 (by norm_num)
  have h4 : u ^ (42:ℝ) = u ^ 42 := by norm_num
  have h5 : h ^ 2 ≤ 16 * u ^ (19/3 : ℝ) := by
    calc h ^ 2 ≤ (4 * u ^ 21) ^ 2 := pow_le_pow_left₀ hh0.le (field_le hu hM hl hh) 2
      _ = 16 * u ^ 42 := by ring
      _ ≤ _ := by rw [← h4]; gcongr
  linarith

include h1 hp

/-- The expected cost of a visit times the magnetization. -/
theorem total_le (hr : 0 < r) (ht : 0 < Ct) (ha : 0 < Ca) (hc : 0 < Cp) (hε : 0 ≤ ε) :
    M * (4 * pace u M / M ^ 2 + pace u M + 8 * cap u M * (K * (h + s)) ^ 2 +
      pace u M ^ (1/3 : ℝ) * (Ct * price u M * (r * M) ^ (-(6 - 4 * (15/31)) : ℝ) *
        Real.log (2 / price u M) ^ 2 + ε) +
      2 * cap u M * (Ca * (s ^ (1/3 : ℝ) + h ^ 2) + ε) +
      8 * cap u M * q ^ 2 * (Cp * price u M ^ (15/31 : ℝ) + ε) +
      6 * (Ct * price u M * (r * cap u M) ^ (-(6 - 4 * (15/31)) : ℝ) *
        Real.log (2 / price u M) ^ 2 + ε)) ≤
      factor r Ct Ca Cp q K * gauge u M + (13 + 24 * q ^ 2) * ε := by
  have a1 := plain_le hu hu1 hM
  have a2 := small_le hu hu1 hM hl hp hr
  have a3 := defect_le hu hu1 hM hl
  have a4 := large_le hu hu1 hM hl hp hr
  have a5 := sum_sq_le hu hu1 hM hl hh hh0 hs0 hs
  have a6 := source_le hu hu1 hM hl hh hh0 hs0 hs
  have a7 : 0 < cap u M := (by positivity : 0 < 2 * M).trans_le (cap_ge hu hM)
  have a8 := cap_le hu hM h1 hp
  have a9 : 0 ≤ price u M ^ (15/31 : ℝ) := Real.rpow_nonneg (price_pos hu hM).le _
  have b0 : 0 ≤ u ^ (19/3 : ℝ) := Real.rpow_nonneg hu.le _
  have b1 : pace u M ^ (1/3 : ℝ) ≤ 1 :=
    Real.rpow_le_one (pace_pos hu hM).le (pace_le hu hu1 h1) (by norm_num)
  have b2 : 0 ≤ pace u M ^ (1/3 : ℝ) := Real.rpow_nonneg (pace_pos hu hM).le _
  set P := price u M ^ (15/31 : ℝ)
  set U := u ^ (19/3 : ℝ)
  set L := cap u M
  have c1 : M * (8 * L * (K * (h + s)) ^ 2) ≤ 200 * K ^ 2 * (M * (L * (P + U))) := by
    calc _ = 8 * K ^ 2 * (M * L) * (h + s) ^ 2 := by ring
      _ ≤ 8 * K ^ 2 * (M * L) * (25 * (P + U)) := by gcongr; linarith
      _ = _ := by ring
  have c2 : M * (2 * L * (Ca * (s ^ (1/3 : ℝ) + h ^ 2))) ≤ 34 * Ca * (M * (L * (P + U))) := by
    calc _ = 2 * Ca * (M * L) * (s ^ (1/3 : ℝ) + h ^ 2) := by ring
      _ ≤ 2 * Ca * (M * L) * (17 * (P + U)) := by gcongr; linarith
      _ = _ := by ring
  have c3 : M * (8 * L * q ^ 2 * (Cp * P)) ≤ 8 * q ^ 2 * Cp * (M * (L * (P + U))) := by
    calc _ = 8 * q ^ 2 * Cp * (M * L) * P := by ring
      _ ≤ 8 * q ^ 2 * Cp * (M * L) * (P + U) := by gcongr; linarith
      _ = _ := by ring
  have c4 : M * (pace u M ^ (1/3 : ℝ) * ε) ≤ ε := by
    calc _ ≤ 1 * (1 * ε) := by gcongr
      _ = ε := by ring
  have c5 : M * (2 * L * ε) ≤ 6 * ε := by
    calc _ ≤ 1 * (2 * 3 * ε) := by gcongr
      _ = _ := by ring
  have c6 : M * (8 * L * q ^ 2 * ε) ≤ 24 * q ^ 2 * ε := by
    calc _ ≤ 1 * (8 * 3 * q ^ 2 * ε) := by gcongr
      _ = _ := by ring
  have c7 : M * ε ≤ ε := mul_le_of_le_one_left hε h1
  have c8 := mul_le_mul_of_nonneg_left a3
    (by positivity : 0 ≤ 200 * K ^ 2 + 34 * Ca + 8 * q ^ 2 * Cp)
  have c9 := mul_le_mul_of_nonneg_left a2 ht.le
  have c0 := mul_le_mul_of_nonneg_left a4 ht.le
  unfold factor
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Variance
end
