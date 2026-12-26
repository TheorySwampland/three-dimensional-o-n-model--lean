module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Schedule.Limit
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Closure.Input

/-! After paying for all replicas, 0.00007 remains in the exponent to
absorb any fixed number of powers of the logarithmic cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Expense

open Filter Schedule
open scoped Topology

theorem rate_eq {t : ℝ} (ht : 0 < t) :
    t ^ (-0.00001 : ℝ) * t ^ (0.40013 : ℝ) =
    t ^ Closure.power * t ^ (0.00007 : ℝ) := by
  rw [← Real.rpow_add ht, ← Real.rpow_add ht]
  norm_num [Closure.power]

theorem absorb (m : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ {n a : ℝ}, 0 ≤ n →
      a ≤ B * size t ^ m * t ^ (0.40013 : ℝ) * n →
      (1 + |Real.log t|) * (copies t : ℝ) * size t ^ 4 * a ≤ 2 * B * t ^ Closure.power * n := by
  have hlim := size_pow_zero (m + 5) (by norm_num : (0 : ℝ) < 0.00007)
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)
  filter_upwards [self_mem_nhdsWithin, hsmall,
    hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with t ht ht' hlim'
  change 0 < t at ht
  intro n a hn ha
  have hs := size_pos t
  have hl : 1 + |Real.log t| ≤ size t := by
    unfold size
    linarith only [level_ge t, abs_nonneg (Real.log t)]
  calc
    _ ≤ size t * (2 * t ^ (-0.00001 : ℝ)) * size t ^ 4 *
        (B * size t ^ m * t ^ (0.40013 : ℝ) * n) :=
      (mul_le_mul_of_nonneg_left ha (by positivity)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul hl (copies_upper ht ht'.le) (Nat.cast_nonneg _) hs.le) (by positivity))
          (by positivity))
    _ = 2 * B * (t ^ (-0.00001 : ℝ) * t ^ (0.40013 : ℝ)) * n * size t ^ (m + 5) := by
      rw [pow_add]; ring
    _ = 2 * B * t ^ Closure.power * n * (size t ^ (m + 5) * t ^ (0.00007 : ℝ)) := by
      rw [rate_eq ht]; ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hlim'.le

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Expense
end
