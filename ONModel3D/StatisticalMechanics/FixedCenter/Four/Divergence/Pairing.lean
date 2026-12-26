module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Divergence.First

/-! The rotation identity for the density coefficients converts the first variation
to a pairing with the Hessian. The diagonal term accounts for unit Gaussian noise.
See center/weaker.md (2). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Divergence

open MeasureTheory Elliptic
open scoped ContDiff

variable {ι : Type} [Fintype ι] [DecidableEq ι] {μ : Measure (ι → ℝ)}
  {ρ ψ : (ι → ℝ) → ℝ} {A : ι → (ι → ℝ) → ℝ} {H : ι → ι → (ι → ℝ) → ℝ}

def coefficient (A : ι → (ι → ℝ) → ℝ) (H : ι → ι → (ι → ℝ) → ℝ)
    (i j : ι) (x : ι → ℝ) : ℝ := H i j x + (if i = j then A i x else 0)

theorem coefficient_c1 (ha : ∀ i, ContDiff ℝ 1 (A i)) (hH : ∀ i j, ContDiff ℝ 1 (H i j))
    (i j : ι) : ContDiff ℝ 1 (coefficient A H i j) := by
  unfold coefficient
  by_cases h : i = j
  · simp only [ite_eq_left h]
    exact (hH i j).add (ha i)
  · simp only [ite_eq_right h, add_zero]
    exact hH i j

theorem D_coefficient (ha : ∀ i, ContDiff ℝ 1 (A i)) (hH : ∀ i j, ContDiff ℝ 1 (H i j))
    (i j : ι) (x : ι → ℝ) :
    D j (coefficient A H i j) x = D j (H i j) x + if i = j then D i (A i) x else 0 := by
  unfold coefficient
  by_cases h : i = j
  · subst j
    simp only [ite_true, D, fderiv_fun_add ((hH i i).differentiable one_ne_zero x)
      ((ha i).differentiable one_ne_zero x), add_apply]
  · simp only [ite_eq_right h, add_zero]

theorem row_pairing (ha : ∀ i, ContDiff ℝ 1 (A i)) (hH : ∀ i j, ContDiff ℝ 1 (H i j))
    (hA : ∀ i x, x i * A i x = -(∑ j, D j (H i j) x) - D i (A i) x)
    (hψ : ContDiff ℝ ∞ ψ) (hk : HasCompactSupport ψ) (i : ι) :
    ∫ x, x i * A i x * D i ψ x =
      ∑ j, ∫ x, coefficient A H i j x * D j (D i ψ) x := by
  have he (x : ι → ℝ) : x i * A i x * D i ψ x =
      -(∑ j, D j (coefficient A H i j) x * D i ψ x) := by
    rw [hA, ← Finset.sum_mul]
    simp only [D_coefficient ha hH, Finset.sum_add_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    ring
  have hc (j) := coefficient_c1 ha hH i j
  have hd := c1 (smooth_D hψ i)
  have hi (j) : Integrable fun x => D j (coefficient A H i j) x * D i ψ x :=
    ((continuous_D (hc j) j).mul hd.continuous).integrable_of_hasCompactSupport
      (compact_D hk i).mul_left
  simp only [he]
  rw [integral_neg, integral_finsetSum _ fun j _ => hi j, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => (ibp (hc j) hd (compact_D hk i) j).symm

theorem pairing (hμ : Density μ ρ) (ha : ∀ i, ContDiff ℝ 1 (A i))
    (hH : ∀ i j, ContDiff ℝ 1 (H i j))
    (hA : ∀ i x, x i * A i x = -(∑ j, D j (H i j) x) - D i (A i) x)
    (hψ : ContDiff ℝ ∞ ψ) (hk : HasCompactSupport ψ) :
    (∫ x, observable x * L ρ A ψ x ∂μ) / 2 =
      ∑ i, ∑ j, ∫ x, coefficient A H i j x * D j (D i ψ) x := by
  rw [observable_pairing hμ ha hψ hk]
  exact Finset.sum_congr rfl fun i _ => row_pairing ha hH hA hψ hk i

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Divergence
end
