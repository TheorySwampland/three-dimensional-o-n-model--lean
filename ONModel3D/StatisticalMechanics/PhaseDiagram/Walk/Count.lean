module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Walk.Parity
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Walk.Pairs
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Walk.Integer
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring

/-! Match the three-coordinate convolution with the integer return
count in ising-ii/random.md, lines 126–132. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Walk

variable {a : ℕ → ℝ}

private theorem paired_term (he : ∀ j, a (2*j) = ((2*j).choose j : ℝ) / 4^j)
    {j n : ℕ} (hj : j ≤ n) :
    a (2*j) * a (2*(n-j)) * ((2*n).choose (2*j) : ℝ) =
      ((2*n).choose n : ℝ) * (n.choose j : ℝ)^2 / 4^n := by
  rw [he, he, div_mul_div_comm, ← pow_add, Nat.add_sub_of_le hj, div_mul_eq_mul_div,
    mul_comm (_ * _) (((2*n).choose (2*j)) : ℝ), ← mul_assoc]
  exact congrArg (· / (4:ℝ)^n) (by exact_mod_cast choose_pairs hj)

theorem double_count (ha : ∀ j, a (2*j+1) = 0)
    (he : ∀ j, a (2*j) = ((2*j).choose j : ℝ) / 4^j) (n : ℕ) :
    convolution a a (2*n) = ((2*n).choose n : ℝ)^2 / 4^n := by
  rw [convolution_even ha]
  have hs : (∑ j ∈ Finset.range (n+1), (n.choose j : ℝ)^2) = ((2*n).choose n : ℝ) := by
    exact_mod_cast sum_choose_sq n
  refine (Finset.sum_congr rfl fun j hj => paired_term he (Finset.mem_range_succ_iff.mp hj)).trans ?_
  rw [← Finset.sum_div, ← Finset.mul_sum, hs, sq]

theorem triple_count (ha : ∀ j, a (2*j+1) = 0)
    (he : ∀ j, a (2*j) = ((2*j).choose j : ℝ) / 4^j) (n : ℕ) :
    convolution (convolution a a) a (2*n) = (count n : ℝ) / 4^n := by
  rw [convolution_even (convolution_odd ha ha), count, Nat.cast_mul, Nat.cast_sum,
    Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hd : convolution a a (2*j) = ((2*j).choose j : ℝ) * a (2*j) := by
    rw [double_count ha he, he, ← mul_div_assoc, sq]
  rw [hd, mul_assoc _ (a (2*j)), mul_assoc,
    paired_term he (Finset.mem_range_succ_iff.mp hj), term, Nat.cast_mul, Nat.cast_pow]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Walk
