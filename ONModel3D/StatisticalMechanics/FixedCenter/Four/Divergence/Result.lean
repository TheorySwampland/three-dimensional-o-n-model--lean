module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Divergence.Test
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Elliptic.Result

/-! The variance bound for the noisy quadratic observable, from the pointwise
variation and rotation identities in center/weaker.md and anisotropy/virtual.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Divergence

open MeasureTheory Elliptic
open scoped ContDiff

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {μ : Measure (ι → ℝ)} [IsProbabilityMeasure μ]
  {ρ : (ι → ℝ) → ℝ} {A : ι → (ι → ℝ) → ℝ}
  {q H R : ι → ι → (ι → ℝ) → ℝ}

theorem variance_le (hμ : Density μ ρ) (ha : ∀ i, ContDiff ℝ 1 (A i))
    (ha' : ∀ i x, 0 < A i x) (hc : ∃ C : ℝ, 0 ≤ C ∧ ∀ i x, A i x ≤ C * ρ x)
    (hF : MemLp observable 2 μ)
    (hq : ∀ i j, ContDiff ℝ 2 (q i j)) (hq' : ∀ i j x, 0 ≤ q i j x)
    (hH : ∀ i j, ContDiff ℝ 1 (H i j))
    (hR : ∀ i j, Integrable (R i j)) (hR' : ∀ i j x, 0 ≤ R i j x)
    (hRH : ∀ i j x, (H i j x + (if i = j then A i x else 0)) ^ 2 ≤ R i j x * q i j x)
    (hA : ∀ i x, x i * A i x = -(∑ j, D j (H i j) x) - D i (A i) x)
    (hL : ∀ ψ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∀ x,
      ∑ i, ∑ j, term (q i j) i j ψ x ≤ ρ x * L ρ A ψ x ^ 2) :
    (∫ x, (observable x - ∫ y, observable y ∂μ) ^ 2 ∂μ) ≤ 4 * ∑ i, ∑ j, ∫ x, R i j x :=
  Elliptic.variance_le hμ.measure hμ.continuous hμ.pos ha ha' hc hF
    (mul_nonneg (by norm_num) (sum_nonneg hR')) (test_le hμ ha hq hq' hH hR hR' hRH hA hL)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Divergence
end
