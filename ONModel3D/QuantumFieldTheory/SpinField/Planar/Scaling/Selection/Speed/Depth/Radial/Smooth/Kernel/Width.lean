module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The square root of a padded tail sum pays for the widening of the
kernel. Its decreases dominate the additional mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Smooth

open Filter Real
open scoped Topology

theorem exists_rate {g : ℕ → ℝ} (hg : ∀ j, 0 ≤ g j) (hs : Summable g) :
    ∃ q : ℕ → ℝ, (∀ j, 0 < q j) ∧ (∀ j, q j ≤ 1) ∧ Tendsto q atTop (𝓝 0) ∧
      Summable fun j => g j / q j ^ 2 := by
  let T (j : ℕ) := ∑' a, g (a + j)
  let A (j : ℕ) := T j + (1 / 2 : ℝ) ^ j
  let B (j : ℕ) := sqrt (A j)
  have hT (j : ℕ) : T j = g j + T (j + 1) := by
    have h := (summable_nat_add_iff j).mpr hs
    simpa only [T, Finset.sum_range_one, zero_add, Nat.add_assoc, Nat.add_comm 1 j]
      using (h.sum_add_tsum_nat_add 1).symm
  have hA (j : ℕ) : 0 < A j :=
    add_pos_of_nonneg_of_pos (tsum_nonneg fun _ => hg _) (by positivity)
  have hB (j : ℕ) : 0 < B j := sqrt_pos.mpr (hA j)
  have hdiff (j : ℕ) : g j ≤ A j - A (j + 1) := by
    dsimp only [A]
    rw [hT j, pow_succ]
    linarith only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) j]
  have hBmono (j : ℕ) : B (j + 1) ≤ B j :=
    sqrt_le_sqrt (sub_nonneg.mp ((hg j).trans (hdiff j)))
  have hweight : Summable fun j => g j / B j := by
    apply summable_of_sum_range_le (c := 2 * B 0) (fun j => div_nonneg (hg j) (hB j).le)
    intro N
    calc
      _ ≤ ∑ j ∈ Finset.range N, 2 * (B j - B (j + 1)) := by
        apply Finset.sum_le_sum
        intro j _
        apply (div_le_iff₀ (hB j)).mpr
        calc
          g j ≤ B j ^ 2 - B (j + 1) ^ 2 := by
            simpa only [B, sq_sqrt (hA _).le] using hdiff j
          _ = (B j + B (j + 1)) * (B j - B (j + 1)) := by ring
          _ ≤ (2 * B j) * (B j - B (j + 1)) :=
            mul_le_mul_of_nonneg_right (by linarith only [hBmono j])
              (sub_nonneg.mpr (hBmono j))
          _ = (2 * (B j - B (j + 1))) * B j := by ring
      _ = 2 * (B 0 - B N) := by rw [← Finset.mul_sum, Finset.sum_range_sub']
      _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_self _ (hB N).le) (by norm_num)
  let q (j : ℕ) := sqrt (min 1 (B j))
  have hmin (j : ℕ) : 0 < min 1 (B j) := lt_min one_pos (hB j)
  refine ⟨q, fun j => sqrt_pos.mpr (hmin j), fun j => ?_, ?_, ?_⟩
  · simpa only [q, sqrt_one] using sqrt_le_sqrt (min_le_left 1 (B j))
  · have hAt : Tendsto A atTop (𝓝 0) := by
      simpa only [zero_add] using (tendsto_sum_nat_add g).add
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
    have hBt : Tendsto B atTop (𝓝 0) := by simpa only [B, sqrt_zero] using hAt.sqrt
    simpa only [q, min_eq_right zero_le_one, sqrt_zero] using
      ((tendsto_const_nhds (x := (1 : ℝ))).min hBt).sqrt
  · refine (hs.add hweight).of_nonneg_of_le (fun j => div_nonneg (hg j) (sq_nonneg _)) fun j => ?_
    change g j / sqrt (min 1 (B j)) ^ 2 ≤ g j + g j / B j
    rw [sq_sqrt (hmin j).le]
    rcases le_total 1 (B j) with hj | hj
    · rw [min_eq_left hj, div_one]
      exact le_add_of_nonneg_right (div_nonneg (hg j) (hB j).le)
    · rw [min_eq_right hj]
      exact le_add_of_nonneg_left (hg j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Smooth
end
