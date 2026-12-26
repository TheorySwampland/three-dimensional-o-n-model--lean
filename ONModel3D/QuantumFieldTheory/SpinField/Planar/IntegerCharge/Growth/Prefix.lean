module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Setup
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Growth
import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCount
import ONModel3D.StatisticalMechanics.Stiffness.Compact.Local
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The normalized magnetic box sum attains its maximum in each finite
prefix. Cauchy–Schwarz at an attaining radius controls the square by
the bubble at the prescribed outer radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth

open MeasureTheory NonGaussian

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {r R : ℕ}

theorem prefixMaximum_attained (ν : ProbabilityMeasure (SpinConfiguration 2)) (hR : 1 ≤ R) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ R ∧
      prefixMaximum ν R = boxSum ν r / (r : ℝ) ^ (3 / 2 : ℝ) := by
  let f := fun r : ℕ => boxSum ν r / (r : ℝ) ^ (3 / 2 : ℝ)
  obtain ⟨r, hr, he⟩ := ((Set.nonempty_Icc.mpr hR).image f).csSup_mem
    ((Set.finite_Icc 1 R).image f)
  exact ⟨r, hr.1, hr.2, he.symm⟩

theorem le_prefixMaximum (ν : ProbabilityMeasure (SpinConfiguration 2)) (hr : 1 ≤ r)
    (hrR : r ≤ R) :
    boxSum ν r / (r : ℝ) ^ (3 / 2 : ℝ) ≤ prefixMaximum ν R :=
  le_csSup (((Set.finite_Icc 1 R).image _).bddAbove) ⟨r, ⟨hr, hrR⟩, rfl⟩

theorem one_le_prefixMaximum (hν : IsFreeBoundaryState betaChi ν) (hR : 1 ≤ R) :
    1 ≤ prefixMaximum ν R := by
  have h := le_prefixMaximum ν le_rfl hR
  rw [Nat.cast_one, Real.one_rpow, div_one] at h
  exact (Threshold.one_le_boxSum hν 1).trans h

theorem prefixMaximum_le_power {ε C : ℝ} (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (h : ∀ k : ℕ, 1 ≤ k → boxSum ν k ≤ C * (k : ℝ) ^ (3 / 2 + ε))
    (hR : 1 ≤ R) : prefixMaximum ν R ≤ C * (R : ℝ) ^ ε := by
  obtain ⟨r, hr, hrR, he⟩ := prefixMaximum_attained ν hR
  have hp : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  rw [he]
  refine (div_le_div_of_nonneg_right (h r hr) (by positivity)).trans ?_
  rw [add_comm (3/2 : ℝ), Real.rpow_add hp, ← mul_assoc, mul_div_cancel_right₀ _ (by positivity)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hp.le (Nat.cast_le.mpr hrR) hε) hC

theorem boxSum_le_prefixMaximum (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hr : 1 ≤ r) (hrR : r ≤ R) :
    boxSum ν r ≤ prefixMaximum ν R * (r : ℝ) ^ (3 / 2 : ℝ) :=
  (div_le_iff₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hr) _)).mp (le_prefixMaximum ν hr hrR)

/-- The normalized susceptibility is tested at a maximizing radius, but
the square sum is taken on the whole outer cube. -/
theorem prefixMaximum_sq_le_bubble (ν : ProbabilityMeasure (SpinConfiguration 2)) (hR : 1 ≤ R) :
    prefixMaximum ν R ^ 2 ≤ 27 * bubble ν R := by
  obtain ⟨r, hr, hrR, he⟩ := prefixMaximum_attained ν hR
  have hp : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hc : ((box r).card : ℝ) ≤ 27 * (r : ℝ)^3 := by
    have h := StatisticalMechanics.Stiffness.Compact.box_card_le 1 hr
    norm_num at h
    exact h
  have hb : bubble ν r ≤ bubble ν R :=
    Finset.sum_le_sum_of_subset_of_nonneg (Critical.Cut.box_subset hrR) (fun _ _ _ => sq_nonneg _)
  have hs : boxSum ν r ^ 2 ≤ (box r).card * bubble ν r := by
    simpa only [boxSum, bubble, one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] using
      Finset.sum_mul_sq_le_sq_mul_sq (box r) (fun _ => (1 : ℝ)) (twoPoint ν)
  have hrpow : ((r : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (r : ℝ) ^ 3 := by
    rw [← Real.rpow_mul_natCast hp.le, show (3 / 2 : ℝ) * ↑(2 : ℕ) = ↑(3 : ℕ) by norm_num,
      Real.rpow_natCast]
  rw [he, div_pow, hrpow, div_le_iff₀ (by positivity), mul_right_comm (27:ℝ)]
  exact hs.trans (mul_le_mul hc hb (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))

/-- The same positive exponent works in both conclusions of record.md (2). -/
theorem bubbleGrowth (hg : PrefixGrowth ν) :
    ∃ ε c₁ c₂ : ℝ, 0 < ε ∧ 0 < c₁ ∧ 0 < c₂ ∧ ∀ R : ℕ, 2 ≤ R →
      c₁ * (R : ℝ) ^ ε ≤ prefixMaximum ν R ∧
      c₂ * (R : ℝ) ^ (2 * ε) ≤ bubble ν R := by
  obtain ⟨ε, c, hε, hc, h⟩ := hg
  refine ⟨ε, c, c^2 / 27, hε, hc, by positivity, fun R hR => ⟨h R hR, ?_⟩⟩
  have hs := (pow_le_pow_left₀ (by positivity) (h R hR) 2).trans
    (prefixMaximum_sq_le_bubble ν (by omega : 1 ≤ R))
  rw [mul_pow] at hs
  rw [mul_comm 2 ε, Real.rpow_mul (Nat.cast_nonneg _), Real.rpow_two, div_mul_eq_mul_div,
    div_le_iff₀ (by norm_num), mul_comm (bubble ν R)]
  exact hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth
