module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Elliptic.Test

/-! The quadratic observable and one coefficient of the second variation in a
Gaussian record. All coefficients carry the record density. See anisotropy/virtual.md
(7)–(8) and center/weaker.md (2). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Divergence

open Elliptic

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def observable (x : ι → ℝ) : ℝ := ∑ i, x i ^ 2

/-- The expansion against the first two derivatives of the density coefficient
`q`, with the diagonal Gaussian variance already subtracted. -/
def term (q : (ι → ℝ) → ℝ) (i j : ι) (ψ : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ :=
  D i (D j q) x * D i ψ x * D j ψ x +
  D i q x * D i ψ x * D j (D j ψ) x +
  D j q x * D i (D i ψ) x * D j ψ x +
  q x * D i (D i ψ) x * D j (D j ψ) x

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Divergence
end
