module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Column.Definition
public import Mathlib.Data.Matrix.Basic

/-! The actual-field readings on one easy plane, `center/pair.md`. The
field profile is kept explicit so that zero-field sites can be omitted
from both Ward sums. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Marked

variable {I : Type} [Fintype I]

structure Basic (x A : I → ℝ) (B H : I → I → ℝ) (K : Matrix I I ℝ) (g : I → ℝ) : Prop where
  x_nonneg : ∀ i, 0 ≤ x i
  x_le : ∀ i, x i ≤ 1
  A_lower : ∀ i, x i ^ 4 ≤ A i
  A_upper : ∀ i, A i ≤ x i ^ 2
  B_nonneg : ∀ i j, 0 ≤ B i j
  B_symm : ∀ i j, B i j = B j i
  B_diag : ∀ i, B i i = A i
  B_lower : ∀ i j, x i * x j - 2 * K i j ≤ B i j
  B_minor : ∀ i j, A i * x j ≤ 2 * x i * B i j
  H_nonneg : ∀ i j, 0 ≤ H i j
  H_upper : ∀ i j, H i j ≤ 2 * x i * K i j
  H_le : ∀ i j, H i j ≤ x j
  H_sum : ∀ i, ∑ j, g j * H i j = A i
  K_nonneg : ∀ i j, 0 ≤ K i j
  K_le : ∀ i j, K i j ≤ 1
  K_symm : ∀ i j, K i j = K j i
  K_sum : ∀ i, ∑ j, g j * K i j = x i

theorem Basic.A_nonneg {x A g : I → ℝ} {B H : I → I → ℝ} {K : Matrix I I ℝ}
    (h : Basic x A B H K g) (i : I) : 0 ≤ A i :=
  (by positivity : 0 ≤ x i ^ 4).trans (h.A_lower i)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Marked
end
