module

public import ONModel3D.StatisticalMechanics.Directional.Signs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring

/-! Contract the fourth sign moment with two copies of a vector,
ising-ii/random.md, lines 36–58, equation (4). -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem sum_pairs (x : ι → ℝ) (i j : ι) :
    (∑ k, ∑ l, (if (i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ j = k)
      then (1 : ℝ) else 0) * (x k * x l)) =
      if i = j then ∑ k, (x k)^2 else 2 * x i * x j := by
  by_cases hij : i = j
  · subst j
    have he (k l : ι) : ((i = i ∧ k = l) ∨ (i = k ∧ i = l) ∨ (i = l ∧ i = k)) ↔ k = l :=
      by grind
    simp [↓he, ite_mul, sq]
  have he (k l : ι) :
      (if (i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ j = k)
        then (1 : ℝ) else 0) * (x k * x l) =
        (if j = l then (if i = k then x k * x l else 0) else 0) +
        (if i = l then (if j = k then x k * x l else 0) else 0) := by
    split_ifs <;> grind
  simp only [↓he, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    ite_eq_right hij]
  ring

theorem sum_cube (x : ι → ℝ) (i j : ι) :
    (∑ ω : ι → Bool, (∑ k, sign (ω k) * x k)^2 * sign (ω i) * sign (ω j)) =
      (Fintype.card (ι → Bool) : ℝ) * (if i = j then ∑ k, (x k)^2 else 2 * x i * x j) := by
  rw [← sum_pairs]
  simp only [sq, Finset.sum_mul_sum]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← mul_assoc, ← sum_sign_four, Finset.sum_mul]
  exact Finset.sum_congr rfl fun ω _ => by ring

end QFTModel.ONModel3D.StatisticalMechanics.Directional
end
