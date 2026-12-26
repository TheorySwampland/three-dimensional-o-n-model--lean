module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Star.Definition

/-! Every charged reading has the same positive vacuum prefactor,
including zero coefficients from unbalanced charges. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Star

open NonGaussian.Bridge Sector

variable {I E : Type} [Fintype I] [Fintype E] (g : Graph I E)
variable (v w : I → ℝ) (hv : 0 ≤ v) (hw : 0 ≤ w) (p n s t h l : I → ℕ)

theorem vacuum_ratio_pos : 0 < vacuum (star g v w hv hw) 1 / vacuum g 1 ^ 3 :=
  div_pos (vacuum_pos ..) (pow_pos (vacuum_pos ..) _)

theorem reading_nonneg : 0 ≤ reading g v w hv hw p n s t h l :=
  mul_nonneg (vacuum_ratio_pos g v w hv hw).le (residual_nonneg ..)

theorem reading_le_vacuum :
    reading g v w hv hw p n s t h l ≤ vacuum (star g v w hv hw) 1 / vacuum g 1 ^ 3 :=
  mul_le_of_le_one_right (vacuum_ratio_pos g v w hv hw).le (residual_le_one _ le_rfl _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Star
