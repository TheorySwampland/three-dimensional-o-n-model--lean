module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Elliptic.Density

/-! Compactly supported smooth functions and their images. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Elliptic

open MeasureTheory
open scoped ContDiff

variable {ι : Type} [Fintype ι] [DecidableEq ι] {μ : Measure (ι → ℝ)}
  {A : ι → (ι → ℝ) → ℝ} {ρ φ ψ : (ι → ℝ) → ℝ}

omit [DecidableEq ι] in
theorem c1 (hf : ContDiff ℝ ∞ φ) : ContDiff ℝ 1 φ :=
  hf.of_le (by simp)

theorem continuous_divergence (ha : ∀ i, ContDiff ℝ 1 (A i)) (hψ : ContDiff ℝ ∞ ψ) :
    Continuous (divergence A ψ) :=
  continuous_finsetSum _ fun i _ =>
    continuous_D ((ha i).mul (c1 (smooth_D hψ i))) i

theorem compact_divergence (A : ι → (ι → ℝ) → ℝ) (hk : HasCompactSupport ψ) :
    HasCompactSupport (divergence A ψ) := by
  unfold divergence
  simp only [← Finset.sum_apply]
  exact HasCompactSupport.finset_sum fun i _ => compact_D (compact_D hk i).mul_left i

theorem integral_divergence (ha : ∀ i, ContDiff ℝ 1 (A i)) (hψ : ContDiff ℝ ∞ ψ)
    (hk : HasCompactSupport ψ) : ∫ x, divergence A ψ x = 0 := by
  unfold divergence
  rw [integral_finsetSum _ fun i _ =>
    (continuous_D ((ha i).mul (c1 (smooth_D hψ i))) i).integrable_of_hasCompactSupport
      (compact_D (compact_D hk i).mul_left i)]
  exact Finset.sum_eq_zero fun i _ =>
    integral_D ((ha i).mul (c1 (smooth_D hψ i))) (compact_D hk i).mul_left i

theorem continuous_L (hρ : Continuous ρ) (hp : ∀ x, 0 < ρ x)
    (ha : ∀ i, ContDiff ℝ 1 (A i)) (hψ : ContDiff ℝ ∞ ψ) : Continuous (L ρ A ψ) :=
  (continuous_divergence ha hψ).neg.div hρ fun x => (hp x).ne'

theorem compact_L (ρ : (ι → ℝ) → ℝ) (A : ι → (ι → ℝ) → ℝ) (hk : HasCompactSupport ψ) :
    HasCompactSupport (L ρ A ψ) := by
  refine (compact_divergence A hk).mono fun x hx => ?_
  contrapose hx
  simp only [Function.notMem_support, L] at hx ⊢
  rw [hx, neg_zero, zero_div]

theorem Density.integral_mul_L (h : Density μ ρ) (A : ι → (ι → ℝ) → ℝ)
    (φ ψ : (ι → ℝ) → ℝ) :
    ∫ x, φ x * L ρ A ψ x ∂μ = -∫ x, φ x * divergence A ψ x := by
  rw [h.integral, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only [L]
  rw [mul_left_comm, mul_div_cancel₀ _ (h.pos x).ne', mul_neg]

theorem Density.integral_L (h : Density μ ρ) (ha : ∀ i, ContDiff ℝ 1 (A i))
    (hψ : ContDiff ℝ ∞ ψ) (hk : HasCompactSupport ψ) : ∫ x, L ρ A ψ x ∂μ = 0 := by
  simpa only [one_mul, integral_divergence ha hψ hk, neg_zero] using
    h.integral_mul_L A (fun _ => 1) ψ

private theorem D_add (hf : ContDiff ℝ 1 φ) (hg : ContDiff ℝ 1 ψ) (i : ι) (x : ι → ℝ) :
    D i (fun y => φ y + ψ y) x = D i φ x + D i ψ x := by
  simp only [D, fderiv_fun_add (hf.differentiable one_ne_zero x) (hg.differentiable one_ne_zero x),
    add_apply]

private theorem D_smul (hf : ContDiff ℝ 1 φ) (t : ℝ) (i : ι) (x : ι → ℝ) :
    D i (fun y => t * φ y) x = t * D i φ x := by
  have he := ((hf.differentiable one_ne_zero x).hasFDerivAt.const_mul t).fderiv
  simp only [D, he, smul_apply, smul_eq_mul]

theorem L_add (ρ : (ι → ℝ) → ℝ) (ha : ∀ i, ContDiff ℝ 1 (A i)) (hf : ContDiff ℝ ∞ φ)
    (hg : ContDiff ℝ ∞ ψ) (x : ι → ℝ) :
    L ρ A (fun y => φ y + ψ y) x = L ρ A φ x + L ρ A ψ x := by
  have he (i : ι) := D_add ((ha i).mul (c1 (smooth_D hf i)))
    ((ha i).mul (c1 (smooth_D hg i))) i x
  simp only [L, divergence, D_add (c1 hf) (c1 hg), mul_add, he, Finset.sum_add_distrib,
    neg_add, add_div]

theorem L_smul (ρ : (ι → ℝ) → ℝ) (ha : ∀ i, ContDiff ℝ 1 (A i)) (hf : ContDiff ℝ ∞ φ)
    (t : ℝ) (x : ι → ℝ) :
    L ρ A (fun y => t * φ y) x = t * L ρ A φ x := by
  have he (i : ι) := D_smul ((ha i).mul (c1 (smooth_D hf i))) t i x
  simp only [L, divergence, D_smul (c1 hf), mul_left_comm (A _ _) t, he, ← Finset.mul_sum,
    ← mul_neg, mul_div_assoc]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Elliptic
end
