module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Pair.Lower.Bound

/-! The joint moment dominates the leading terms up to flipped crossings
and choices of different marks. The larger charge imbalances have no
leading term. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Pair

open NonGaussian.Bridge

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (g : Graph I E)
    (p n s t : I → ℕ) {a b : I → ℕ}

private theorem flip_le_cost (a b : I → ℕ) : flip g p n s t a b ≤ cost g p n s t a b :=
  ((le_add_of_nonneg_left (extra_nonneg g p n s t a b)).trans
    (le_add_of_nonneg_right (marked_nonneg ..))).trans
    (le_add_of_nonneg_right (different_nonneg ..))

private theorem marked_different_le_cost (a b : I → ℕ) :
    marked g p n s t a b + different g p n s t a b ≤ cost g p n s t a b :=
  add_le_add (le_add_of_nonneg_left (add_nonneg (extra_nonneg ..) (flip_nonneg ..))) le_rfl

theorem lower (h : total b ≤ total a) :
    leading g p n s t a b ≤ joint g p n s t a b +
      (cost g p n s t a b + cost g s t p n a b) := by
  by_cases he : total a = total b
  · rw [leading_even g p n s t he]
    exact (empty_le_joint g p n s t he).trans
      (add_le_add le_rfl (add_le_add (flip_le_cost ..) (flip_le_cost ..)))
  by_cases ho : total a = total b + 1
  · rw [leading_odd g p n s t ho]
    refine (pick_le_joint g p n s t ho).trans ?_
    rw [add_assoc, add_right_comm (marked g p n s t a b)]
    exact add_le_add le_rfl (add_le_add (marked_different_le_cost ..)
      ((le_add_of_nonneg_right (different_nonneg ..)).trans (marked_different_le_cost ..)))
  rw [leading_large g p n s t (by omega)]
  exact add_nonneg (joint_nonneg ..) (add_nonneg (cost_nonneg ..) (cost_nonneg ..))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Pair
