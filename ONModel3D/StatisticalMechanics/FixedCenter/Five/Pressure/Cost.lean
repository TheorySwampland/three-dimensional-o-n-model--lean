module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Pressure.Tail
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Statement

/-! Combining the two tails, the prediction and the anisotropy at a single visit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Pressure

open Moderate.Variance (gauge pace pace_pos pace_le plain_le)

variable {u M s h r Ct Ca Cp ε : ℝ}

theorem sum_le (hu : 0 < u) (hu1 : u ≤ 1) (hM : 0 < M) (hl : u ^ 2 ≤ 4 * M)
    (hh : u ^ Q = h * M) (hs : s ≤ u ^ (Q - 4)) : h + s ≤ 5 * u ^ 18 := by
  have h1 : s ≤ u ^ 18 := by
    rw [← Real.rpow_natCast]
    exact hs.trans (Real.rpow_le_rpow_of_exponent_ge hu hu1 (by norm_num [Q]))
  have h2 : h ≤ 4 * u ^ 18 := by
    refine le_of_mul_le_mul_right ?_ hM
    calc
      h * M = u ^ Q := hh.symm
      _ ≤ u ^ 20 := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_ge hu hu1 (by norm_num [Q])
      _ = u ^ 18 * u ^ 2 := by ring
      _ ≤ u ^ 18 * (4 * M) := by gcongr
      _ = _ := by ring
  linarith

theorem sum_small {K : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) (hM : 0 < M) (hl : u ^ 2 ≤ 4 * M)
    (hh : u ^ Q = h * M) (hs : s ≤ u ^ (Q - 4)) (hK : 0 < K) (hK' : 160 * K * u ≤ 1) :
    8 * (K * (h + s)) ≤ M := by
  have h1 := sum_le hu hu1 hM hl hh hs
  have h2 : u ^ 18 ≤ u ^ 3 := pow_le_pow_of_le_one hu.le hu1 (by norm_num)
  have h3 : u ^ 3 ≤ 4 * M * u := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right hl hu.le
  calc
    _ ≤ 8 * (K * (5 * (4 * M * u))) := by gcongr; linarith
    _ = M * (160 * K * u) := by ring
    _ ≤ M * 1 := by gcongr
    _ = M := mul_one M

theorem source_le (hu : 0 < u) (hu1 : u ≤ 1) (hM : 0 < M) (hl : u ^ 2 ≤ 4 * M)
    (hh : u ^ Q = h * M) (hh0 : 0 < h) (hs0 : 0 ≤ s) (hs : s ≤ u ^ (Q - 4)) :
    (h + s) ^ 2 ≤ 25 * u ^ 6 ∧ s ^ (1/3 : ℝ) + h ^ 2 ≤ 26 * u ^ 6 := by
  have h1 : (h + s) ^ 2 ≤ 25 * u ^ 6 := by
    calc
      _ ≤ (5 * u ^ 18) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (sum_le hu hu1 hM hl hh hs) 2
      _ = 25 * u ^ 36 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hu.le hu1 (by norm_num)) (by norm_num)
  have h2 : s ^ (1/3 : ℝ) ≤ u ^ 6 := by
    calc
      _ ≤ (u ^ (Q - 4)) ^ (1/3 : ℝ) := Real.rpow_le_rpow hs0 hs (by norm_num)
      _ ≤ _ := by
        rw [← Real.rpow_mul hu.le, ← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_ge hu hu1 (by norm_num [Q])
  have h3 : h ^ 2 ≤ (h + s) ^ 2 := by gcongr; linarith
  exact ⟨h1, by linarith⟩

/-- A uniform multiplier for the variance gauge. -/
def factor (r Ct Ca Cp q K : ℝ) : ℝ :=
  5 + 7 * Ct * tailCost r + 4 * (200 * K ^ 2 + 52 * Ca + 8 * q ^ 2 * Cp)

theorem factor_pos (q K : ℝ) (hr : 0 < r) (ht : 0 < Ct) (ha : 0 < Ca) (hc : 0 < Cp) :
    0 < factor r Ct Ca Cp q K := by
  have := tailCost_pos hr
  unfold factor
  positivity

/-- One visit, with the same finite-volume error for the three input estimates. -/
theorem total_le (q K : ℝ) (hu : 0 < u) (hu1 : u ≤ 1) (hM : 0 < M) (h1 : M ≤ 1)
    (hl : u ^ 2 ≤ 4 * M) (hh : u ^ Q = h * M) (hh0 : 0 < h) (hs0 : 0 ≤ s)
    (hs : s ≤ u ^ (Q - 4)) (hp : price u M ≤ 1) (hr : 0 < r) (ht : 0 < Ct)
    (ha : 0 < Ca) (hc : 0 < Cp) (hε : 0 ≤ ε) :
    M * (4 * pace u M / M ^ 2 + pace u M + 8 * cap u M * (K * (h + s)) ^ 2 +
      pace u M ^ (1/3 : ℝ) * (Ct * price u M * (r * M) ^ (-(6 - 4 * e)) *
        Real.log (2 / price u M) ^ 2 + ε) +
      2 * cap u M * (Ca * (s ^ (1/3 : ℝ) + h ^ 2) + ε) +
      8 * cap u M * q ^ 2 * (Cp * price u M ^ e + ε) +
      6 * (Ct * price u M * (r * cap u M) ^ (-(6 - 4 * e)) *
        Real.log (2 / price u M) ^ 2 + ε)) ≤
      factor r Ct Ca Cp q K * gauge u M + (13 + 24 * q ^ 2) * ε := by
  have a1 := plain_le hu hu1 hM
  have a2 := mul_le_mul_of_nonneg_left (small_le hu hu1 hM hl hp hr) ht.le
  have a3 := mul_le_mul_of_nonneg_left (defect_le hu hu1 hM h1)
    (by positivity : 0 ≤ 200 * K ^ 2 + 52 * Ca + 8 * q ^ 2 * Cp)
  have a4 := mul_le_mul_of_nonneg_left (large_le hu hu1 hM hl hp hr) ht.le
  obtain ⟨a5, a6⟩ := source_le hu hu1 hM hl hh hh0 hs0 hs
  have hL : 0 < cap u M := by unfold cap; positivity
  have hL3 : cap u M ≤ 3 := by unfold cap; linarith
  have hP : 0 ≤ price u M ^ e := Real.rpow_nonneg (price_pos hu hM).le _
  have hb : pace u M ^ (1/3 : ℝ) ≤ 1 :=
    Real.rpow_le_one (pace_pos hu hM).le (pace_le hu hu1 h1) (by norm_num)
  have hb0 : 0 ≤ pace u M ^ (1/3 : ℝ) := Real.rpow_nonneg (pace_pos hu hM).le _
  set P := price u M ^ e
  set L := cap u M
  have c1 : M * (8 * L * (K * (h + s)) ^ 2) ≤ 200 * K ^ 2 * (M * (L * (P + u ^ 6))) := by
    calc
      _ = 8 * K ^ 2 * (M * L) * (h + s) ^ 2 := by ring
      _ ≤ 8 * K ^ 2 * (M * L) * (25 * (P + u ^ 6)) := by gcongr; linarith
      _ = _ := by ring
  have c2 : M * (2 * L * (Ca * (s ^ (1/3 : ℝ) + h ^ 2))) ≤
      52 * Ca * (M * (L * (P + u ^ 6))) := by
    calc
      _ = 2 * Ca * (M * L) * (s ^ (1/3 : ℝ) + h ^ 2) := by ring
      _ ≤ 2 * Ca * (M * L) * (26 * (P + u ^ 6)) := by gcongr; linarith
      _ = _ := by ring
  have c3 : M * (8 * L * q ^ 2 * (Cp * P)) ≤ 8 * q ^ 2 * Cp * (M * (L * (P + u ^ 6))) := by
    calc
      _ = 8 * q ^ 2 * Cp * (M * L) * P := by ring
      _ ≤ 8 * q ^ 2 * Cp * (M * L) * (P + u ^ 6) := by gcongr; exact le_add_of_nonneg_right (by positivity)
      _ = _ := by ring
  have c4 : M * (pace u M ^ (1/3 : ℝ) * ε) ≤ ε := by
    calc
      _ ≤ 1 * (1 * ε) := by gcongr
      _ = ε := by ring
  have c5 : M * (2 * L * ε) ≤ 6 * ε := by
    calc
      _ ≤ 1 * (2 * 3 * ε) := by gcongr
      _ = _ := by ring
  have c6 : M * (8 * L * q ^ 2 * ε) ≤ 24 * q ^ 2 * ε := by
    calc
      _ ≤ 1 * (8 * 3 * q ^ 2 * ε) := by gcongr
      _ = _ := by ring
  have c7 : M * ε ≤ ε := mul_le_of_le_one_left hε h1
  unfold factor
  linarith only [a1, a2, a3, a4, c1, c2, c3, c4, c5, c6, c7]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Pressure
end
