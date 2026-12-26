module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Schedule.Time

/-! Simultaneous small-parameter conditions for the replica experiment
and the dyadic observation levels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Schedule

open Filter
open scoped Topology

variable {t : ℝ}

private theorem cutoff_size (ht : 0 < t) (ht' : t ≤ 1) (hp : t^(0.00001:ℝ) ≤ 1/24) :
    Real.sqrt (2*(copies t:ℝ)+1)*(2*cutoff t) ≤ width t := by
  have hw := width_pos ht
  have hc := cutoff_pos ht
  have hr : 2*(copies t:ℝ)+1 ≤ 3*(copies t:ℝ) := by linarith only [copies_one ht]
  rw [← div_le_one hw, mul_div_assoc, mul_div_assoc]
  apply (sq_le_sq₀ (by positivity) zero_le_one).mp
  rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow, one_pow]
  linarith only [mul_le_mul_of_nonneg_right hr (sq_nonneg (cutoff t / width t)),
    copies_ratio ht ht', hp]

private theorem level_size {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (ht : 0 < t)
    (hs : size t * t^(0.000005:ℝ) ≤ B/(2*A)) :
    A*((↑(2*level t : ℕ):ℝ)+1) ≤ B*√(copies t:ℝ) := by
  have hl : (↑(2*level t : ℕ):ℝ)+1 ≤ 2*size t := by
    unfold size
    push_cast
    linarith
  refine (mul_le_mul_of_nonneg_left hl hA.le).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (root_lower ht) hB.le)
  rw [Real.rpow_neg ht.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos ht _)]
  linarith only [(le_div_iff₀ (by positivity : 0 < 2*A)).mp hs]

theorem small (D C : ℝ) {ε : ℝ} (hC : 0 < C) (he : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧ t ≤ 1/2 ∧ D^2/2 ≤ (level t:ℝ) ∧
      Real.sqrt (2*(copies t:ℝ)+1)*(2*cutoff t) ≤ width t ∧ 4*cutoff t/width t ≤ ε/4 ∧
      16*((↑(2*level t : ℕ):ℝ)+1) ≤ √(copies t:ℝ) ∧
      8*C*((↑(2*level t : ℕ):ℝ)+1) ≤ ε*√(copies t:ℝ) := by
  have hp := pow_zero (by norm_num : (0:ℝ) < 0.00001)
  have hs := size_zero (by norm_num : (0:ℝ) < 0.000005)
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    level_top.eventually (eventually_ge_atTop (D^2/2)),
    hp.eventually_lt_const (by norm_num : (0:ℝ) < 1/24),
    hp.eventually_lt_const (by positivity : 0 < ε/16),
    hs.eventually_lt_const (by norm_num : (0:ℝ) < 1/(2*16)),
    hs.eventually_lt_const (by positivity : 0 < ε/(2*(8*C)))] with t ht hu hD hp' hr h₁ h₂
  change (0:ℝ) < t at ht
  change t < 1/2 at hu
  refine ⟨ht, hu.le, hD, cutoff_size ht (hu.le.trans (by norm_num)) hp'.le, ?_, ?_,
    level_size (by positivity) he ht h₂.le⟩
  · rw [mul_div_assoc, ratio ht]
    linarith only [hr]
  · simpa only [one_mul] using level_size (by norm_num : (0:ℝ) < 16) one_pos ht h₁.le

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Schedule
end
