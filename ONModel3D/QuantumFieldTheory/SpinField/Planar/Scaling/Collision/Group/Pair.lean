module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Pair.Lower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Pair.Upper

/-! A two-sided estimate for one additional group of vertical edges.
The error always contains two distinct marked occurrences, even if
their sites coincide. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Pair

open NonGaussian.Bridge

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (g : Graph I E)

private theorem bound_of_le (p n s t : I → ℕ) {a b : I → ℕ} (h : total b ≤ total a) :
    |joint g p n s t a b - leading g p n s t a b| ≤ error g p n s t a b := by
  refine le_trans ?_ (le_add_of_nonneg_right
    (add_nonneg (cost_nonneg g n p t s b a) (cost_nonneg g t s n p b a)))
  rw [abs_sub_le_iff]
  exact ⟨sub_le_iff_le_add'.mpr (upper g p n s t h),
    sub_le_iff_le_add'.mpr (lower g p n s t h)⟩

theorem bound (p n s t a b : I → ℕ) :
    |joint g p n s t a b - leading g p n s t a b| ≤ error g p n s t a b := by
  rcases _root_.le_total (total b) (total a) with h | h
  · exact bound_of_le g p n s t h
  rw [joint_comm, leading_comm, error_comm]
  exact bound_of_le g n p t s h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Pair
