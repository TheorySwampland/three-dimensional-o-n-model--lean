module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Sweep.Leaf
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Schedule.Limit

/-! The cost of all logarithms is absorbed by one fixed power.
The estimates are uniform over the effective intensities used by the scans. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Sweep

open Filter Five.Schedule
open scoped Topology

variable {N : ℕ+} {C u v s h : ℝ}

def factor (N : ℕ+) (C : ℝ) : ℝ := 2 * coefficient N * (C * 101) + 32 * Real.exp 4 ^ 2

theorem log_bound (hu : 0 < u) (huv : u ^ 10 ≤ v) (hv1 : v ≤ 1) :
    1 + Real.log v ^ 2 ≤ 101 * size u ^ 2 := by
  have h1 := Real.log_le_log (pow_pos hu 10) huv
  rw [Real.log_pow] at h1
  push_cast at h1
  have hv := (pow_pos hu 10).trans_le huv
  have h2 : |Real.log v| ≤ 10 * size u := by
    rw [abs_of_nonpos (Real.log_nonpos hv.le hv1), size]
    linarith only [h1, level_ge u, neg_le_abs (Real.log u), abs_nonneg (Real.log u)]
  have h3 := sq_le_sq.mpr (h2.trans (le_abs_self _))
  linarith only [h3, one_le_pow₀ (size_one u) (n := 2)]

theorem payment_le (hC : 0 ≤ C) (hu : 0 < u) (huv : u ^ 10 ≤ v) (hv1 : v ≤ 1)
    (hs : (s + h) ^ 2 ≤ Real.sqrt v) :
    payment N s h (C * (1 + Real.log v ^ 2) * Real.sqrt v) ≤
      factor N C * size u ^ 2 * Real.sqrt v := by
  have h0 := coefficient_nonneg N
  have hp := size_pos u
  have h2 := log_bound hu huv hv1
  have h3 : (h + s) ^ 2 ≤ size u ^ 2 * Real.sqrt v := by
    rw [add_comm]
    exact hs.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) (one_le_pow₀ (size_one u)))
  unfold payment loss factor
  linarith only [mul_le_mul_of_nonneg_left h2
    (show 0 ≤ 2 * coefficient N * C * Real.sqrt v by positivity),
    mul_le_mul_of_nonneg_left h3 (show 0 ≤ 32 * Real.exp 4 ^ 2 by positivity)]

theorem factor_eventually (N : ℕ+) (C : ℝ) : ∀ᶠ u in 𝓝[>] (0 : ℝ),
    15 * (factor N C * size u ^ 2) + 12 ≤ u ^ (-0.0001 : ℝ) := by
  have he := size_pow_zero 2 (by norm_num : (0 : ℝ) < 0.0001)
  have ht := pow_zero (by norm_num : (0 : ℝ) < 0.0001)
  have hlim := (he.const_mul (15 * factor N C)).add (ht.const_mul 12)
  simp only [mul_zero, add_zero] at hlim
  filter_upwards [self_mem_nhdsWithin, hlim.eventually_le_const zero_lt_one] with u hu h1
  change 0 < u at hu
  rw [Real.rpow_neg hu.le, ← one_div, le_div_iff₀ (by positivity)]
  linarith only [h1]

theorem costs_le (hC : 0 ≤ C) (hu : 0 < u) (hu1 : u ≤ 1)
    (huv : u ^ 10 ≤ v) (hv1 : v ≤ 1) (hs : (s + h) ^ 2 ≤ Real.sqrt v)
    (hF : 15 * (factor N C * size u ^ 2) + 12 ≤ u ^ (-0.0001 : ℝ)) :
    let B := payment N s h (C * (1 + Real.log v ^ 2) * Real.sqrt v)
    B ≤ rate u v ∧ 15 * B + 12 * u ^ 8 ≤ rate u v ∧ u ^ 5 + 2 * (B + v) ≤ rate u v := by
  have hp := payment_le (N := N) hC hu huv hv1 hs
  have hp0 := payment_nonneg N s h
    (show 0 ≤ C * (1 + Real.log v ^ 2) * Real.sqrt v by positivity)
  have h5 : u ^ 5 ≤ Real.sqrt v :=
    (Real.le_sqrt (pow_pos hu 5).le ((pow_pos hu 10).le.trans huv)).mpr
      (by rw [← pow_mul]; exact huv)
  have h8 := (pow_le_pow_of_le_one hu.le hu1 (by norm_num : (5 : ℕ) ≤ 8)).trans h5
  have hv := (pow_pos hu 10).le.trans huv
  have h1 : v ≤ Real.sqrt v := (Real.le_sqrt hv hv).mpr
    (by rw [sq]; exact mul_le_of_le_one_right hv hv1)
  have h2 := mul_le_mul_of_nonneg_right hF (Real.sqrt_nonneg v)
  dsimp only [rate]
  exact ⟨by linarith only [hp, hp0, h2, Real.sqrt_nonneg v],
    by linarith only [hp, h8, h2], by linarith only [hp, hp0, h2, h1, h5, Real.sqrt_nonneg v]⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Sweep
end
