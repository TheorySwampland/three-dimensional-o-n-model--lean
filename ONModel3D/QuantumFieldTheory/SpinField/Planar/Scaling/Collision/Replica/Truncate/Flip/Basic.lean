module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Truncate.Kernel

/-! Bounds on a split second sheet and the reordering of the two
selected arrows before summing out their ordinary partners. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Truncate

open NonGaussian.Bridge Sector
open Collision.Group (SummableAt)

variable {I E : Type} [Fintype I] [Fintype E] (g : Graph I E)

theorem summable_leaf (w : I → ℝ) (p n s t h l : I → ℕ) :
    SummableAt w (fun a b =>
      residual g 1 (p+a) (n+b) * residual g 1 s t * residual g 1 (h+a) (l+b)) := by
  refine SummableAt.of_bounded w (C := 1) fun a b => ?_
  rw [abs_of_nonneg (mul_nonneg (mul_nonneg (residual_nonneg ..) (residual_nonneg ..))
    (residual_nonneg ..))]
  exact (mul_le_of_le_one_right (mul_nonneg (residual_nonneg ..) (residual_nonneg ..))
    (residual_le_one g le_rfl _ _)).trans
      ((mul_le_of_le_one_right (residual_nonneg ..) (residual_le_one g le_rfl _ _)).trans
        (residual_le_one g le_rfl _ _))

theorem sum_four {J : Type} [Fintype J] (F : J → J → J → J → ℝ) :
    (∑ h, ∑ i, ∑ k, ∑ j, F h i k j) = ∑ i, ∑ j, ∑ h, ∑ k, F h i k j := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm (f := fun j h => ∑ k, F h i k j)]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Truncate
