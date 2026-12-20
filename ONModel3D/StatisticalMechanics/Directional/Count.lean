module

public import ONModel3D.StatisticalMechanics.Directional.Path
import Mathlib.Tactic.Linarith

/-! Reverse counting of self-avoiding paths, ising-ii/random.md, lines 58
and 110. After choosing the first neighbor, the deleted site rules out
one of the six possible directions. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional

private theorem count_zero_le (B : Finset Site) (y : Site) :
    (∑ i ∈ B, count y 0 B i) ≤ 1 := by
  calc
    _ = ∑ i ∈ B, if i = y then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun i hi => by simp [count, path, hi]
    _ ≤ 1 := by rw [Finset.sum_ite_eq']; split <;> simp

private theorem count_swap (B : Finset Site) (y : Site) (n : ℕ) :
    (∑ x ∈ B, count y (n+1) B x) =
      ∑ i ∈ B, ∑ x ∈ around B i, count y n (B.erase x) i := by
  rw [← around_swap B (fun x i => count y n (B.erase x) i)]
  exact Finset.sum_congr rfl fun _ hx => count_step hx

private theorem count_branch (B : Finset Site) (y : Site) (n : ℕ) {i : Site} (hi : i ∈ B) :
    (∑ x ∈ around B i, count y (n+1) (B.erase x) i) ≤ 5 * count y (n+1) B i := by
  let f := count y n (B.erase i)
  calc
    _ ≤ ∑ x ∈ around B i, ∑ j ∈ (around B i).erase x, f j := by
      refine Finset.sum_le_sum fun x hx => ?_
      have hix : i ∈ B.erase x := Finset.mem_erase.mpr
        ⟨Ne.symm (Finset.mem_erase.mp (mem_erase_of_around hx)).1, hi⟩
      rw [count_step hix, around_erase]
      exact Finset.sum_le_sum fun j _ => count_mono y n
        (Finset.erase_subset_erase i (Finset.erase_subset x B)) j
    _ = ∑ x ∈ around B i, ((∑ j ∈ around B i, f j) - f x) :=
      Finset.sum_congr rfl fun _ hx => Finset.sum_erase_eq_sub hx
    _ = (((around B i).card : ℝ) - 1) * count y (n+1) B i := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, sub_mul, one_mul, count_step hi]
    _ ≤ _ := by
      have hcard : ((around B i).card : ℝ) ≤ 6 := by exact_mod_cast card_around B i
      exact mul_le_mul_of_nonneg_right (by linarith) (count_nonneg _ _ _ _)

theorem count_sum_le (B : Finset Site) (y : Site) (n : ℕ) :
    (∑ i ∈ B, count y (n+1) B i) ≤ 6 * (5 : ℝ)^n := by
  induction n with
  | zero =>
    rw [count_swap, pow_zero]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (count_zero_le B y) (by norm_num : (0:ℝ) ≤ 6))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    calc
      _ ≤ ∑ _ ∈ around B i, count y 0 B i :=
        Finset.sum_le_sum fun x _ => count_mono y 0 (Finset.erase_subset x B) i
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_around B i) (count_nonneg _ _ _ _)
  | succ n ih =>
    rw [count_swap, pow_succ, ← mul_assoc, mul_comm _ (5 : ℝ)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (by norm_num : (0:ℝ) ≤ 5))
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun _ hi => count_branch B y n hi

theorem count_all_le (B : Finset Site) (y : Site) (n : ℕ) :
    (∑ i ∈ B, count y n B i) ≤ 6 * (5 : ℝ)^n := by
  cases n with
  | zero => exact (count_zero_le B y).trans (by norm_num)
  | succ n =>
    exact (count_sum_le B y n).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)) (by norm_num))

end QFTModel.ONModel3D.StatisticalMechanics.Directional
end
