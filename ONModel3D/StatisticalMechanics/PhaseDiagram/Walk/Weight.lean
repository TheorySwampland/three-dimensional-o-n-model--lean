module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Walk.Lazy
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Sum nonnegative readings against lazy walk weights, cf. ising-ii/random.md,
lines 126–132. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Walk

theorem lazy_sum (f : ℕ → ℝ) (hf : ∀ m, 0 ≤ f m) (n : ℕ) :
    (∑ j ∈ Finset.range n, (∑ m ∈ Finset.range (j+1), (j.choose m : ℝ) * f m) / 2^j) ≤
      2 * ∑ m ∈ Finset.range n, f m := by
  calc
    _ = ∑ j ∈ Finset.range n, ∑ m ∈ Finset.range n, (j.choose m : ℝ) / 2^j * f m := by
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Finset.sum_div, div_mul_eq_mul_div]
      refine Finset.sum_subset (Finset.range_mono (Finset.mem_range.mp hj)) fun m _ hm => ?_
      have h : j < m := Nat.le_of_not_lt (mt Finset.mem_range.mpr hm)
      simp [Nat.choose_eq_zero_of_lt h]
    _ ≤ _ := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun m _ => ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (lazy_weight n m) (hf m)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Walk
end
