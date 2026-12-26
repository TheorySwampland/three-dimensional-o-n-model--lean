module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Divergence.Cauchy

/-! The variance estimate tested on the image of the weighted elliptic operator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Divergence

open MeasureTheory Elliptic
open scoped ContDiff

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {μ : Measure (ι → ℝ)} {ρ : (ι → ℝ) → ℝ} {A : ι → (ι → ℝ) → ℝ}
  {q H R : ι → ι → (ι → ℝ) → ℝ}

omit [DecidableEq ι] in
theorem sum_nonneg (hR' : ∀ i j x, 0 ≤ R i j x) : 0 ≤ ∑ i, ∑ j, ∫ x, R i j x :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => integral_nonneg (hR' i j)

theorem test_le (hμ : Density μ ρ) (ha : ∀ i, ContDiff ℝ 1 (A i))
    (hq : ∀ i j, ContDiff ℝ 2 (q i j)) (hq' : ∀ i j x, 0 ≤ q i j x)
    (hH : ∀ i j, ContDiff ℝ 1 (H i j))
    (hR : ∀ i j, Integrable (R i j)) (hR' : ∀ i j x, 0 ≤ R i j x)
    (hRH : ∀ i j x, (H i j x + (if i = j then A i x else 0)) ^ 2 ≤ R i j x * q i j x)
    (hA : ∀ i x, x i * A i x = -(∑ j, D j (H i j) x) - D i (A i) x)
    (hL : ∀ ψ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∀ x,
      ∑ i, ∑ j, term (q i j) i j ψ x ≤ ρ x * L ρ A ψ x ^ 2)
    (ψ : (ι → ℝ) → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hk : HasCompactSupport ψ) :
    (∫ x, observable x * L ρ A ψ x ∂μ) ^ 2 ≤
      (4 * ∑ i, ∑ j, ∫ x, R i j x) * ∫ x, L ρ A ψ x ^ 2 ∂μ := by
  have hc := cauchy (fun i j => (coefficient_c1 ha hH i j).continuous)
    (fun i j => (hq i j).continuous) hq' hR hR' hRH hψ hk
  rw [← pairing hμ ha hH hA hψ hk] at hc
  have he := hessian_le hμ ha hq hψ hk (hL ψ hψ hk)
  have h := hc.trans (mul_le_mul_of_nonneg_left he (sum_nonneg hR'))
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Divergence
end
