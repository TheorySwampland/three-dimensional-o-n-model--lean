module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Buffer.Square
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Near a vanishing leaf the Gaussian density stays bounded even
for arbitrarily early times. Its mean is one and the ball of radius
one half is separated from that mean. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Buffer

open MeasureTheory Metric
open Four.Normal (pdf)

variable {β v : ℝ}

def densityCap (β : ℝ) := (2*Real.pi*β)⁻¹ + 4/Real.pi

theorem densityCap_pos (hβ : 0 < β) : 0 < densityCap β := by
  unfold densityCap
  positivity

theorem center_density (hβ : 0 < β) (z : ℂ) :
    pdf β 0 z ≤ densityCap β := by
  unfold Normal.pdf densityCap
  refine (mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))).trans ?_
  exact le_add_of_nonneg_right (by positivity)

private theorem separated {z : ℂ} (hz : z ∈ ball (0 : ℂ) (1/2)) :
    1/2 ≤ ‖z-1‖ := by
  rw [mem_ball, dist_zero_right] at hz
  have h := norm_sub_le (z-1) z
  rw [sub_right_comm, sub_self, zero_sub, norm_neg, norm_one] at h
  linarith

theorem leaf_density (hβ : 0 < β) (hv : 0 < v) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) (1/2)) : pdf v 1 z ≤ densityCap β := by
  let u := 1/(8*v)
  have hu : -‖z-1‖^2/(2*v) ≤ -u := by
    unfold u
    rw [neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) (separated hz) 2) hv.le]
  have hm : u * Real.exp (-u) ≤ 1 :=
    (Real.mul_exp_neg_le_exp_neg_one _).trans (Real.exp_le_one_iff.mpr (by norm_num))
  have hp := Real.pi_pos
  calc
    pdf v 1 z ≤ (2*Real.pi*v)⁻¹ * Real.exp (-u) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu) (by positivity)
    _ = 4/Real.pi * (u * Real.exp (-u)) := by unfold u; field_simp; norm_num
    _ ≤ 4/Real.pi := mul_le_of_le_one_right (by positivity) hm
    _ ≤ densityCap β := le_add_of_nonneg_left (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Buffer
end
