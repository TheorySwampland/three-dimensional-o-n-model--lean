module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Series.Basic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Pair.Basic

/-! Every normalized unperturbed two-sheet term is bounded independently
of its external arms and its number of vertical labels. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica

open NonGaussian.Bridge Sector

variable {I E : Type} [Fintype I] [Fintype E] (g : Graph I E)

theorem abs_joint_le_one (p n s t a b : I → ℕ) :
    |Group.Pair.joint g p n s t a b| ≤ 1 := by
  rw [abs_of_nonneg (Group.Pair.joint_nonneg ..),Group.Pair.joint]
  exact (mul_le_of_le_one_left (residual_nonneg ..) (residual_le_one g le_rfl _ _)).trans
    (residual_le_one g le_rfl _ _)

theorem summable_joint (v : I → ℝ) (p n s t : I → ℕ) :
    Group.SummableAt v (Group.Pair.joint g p n s t) :=
  Group.SummableAt.of_bounded v (abs_joint_le_one g p n s t)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica
