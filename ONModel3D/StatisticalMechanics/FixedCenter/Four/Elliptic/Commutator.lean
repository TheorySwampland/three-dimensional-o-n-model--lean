module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Elliptic.Flux

/-! The difference between the regularized flux and the flux of the
regularization is an integral of translation differences. The kernel
has zero integral by the product rule. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Elliptic

open MeasureTheory
open scoped ContDiff

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → (ι → ℝ) → ℝ}
  {f k : (ι → ℝ) → ℝ}

def error (A : ι → (ι → ℝ) → ℝ) (f k : (ι → ℝ) → ℝ) (i : ι) (x : ι → ℝ) : ℝ :=
  flux A f k i x - A i x * D i (conv f k) x

def kernel (A : ι → (ι → ℝ) → ℝ) (k : (ι → ℝ) → ℝ) (i : ι) (x y : ι → ℝ) : ℝ :=
  (A i y - A i x) * D i k (x-y) - D i (A i) y * k (x-y)

theorem continuous_error (ha : ∀ i, ContDiff ℝ 1 (A i)) (hf : LocallyIntegrable f volume)
    (hk : ContDiff ℝ ∞ k) (hc : HasCompactSupport k) (i : ι) :
    Continuous (error A f k i) :=
  (smooth_flux ha hf hk hc i).continuous.sub
    ((ha i).continuous.mul (smooth_D (smooth_conv hf hk hc) i).continuous)

theorem continuous_kernel (ha : ∀ i, ContDiff ℝ 1 (A i)) (hk : ContDiff ℝ ∞ k)
    (i : ι) (x : ι → ℝ) : Continuous (kernel A k i x) := by
  have hs : Continuous (fun y => x-y) := continuous_const.sub continuous_id
  exact (((ha i).continuous.sub continuous_const).mul
    ((smooth_D hk i).continuous.comp hs)).sub
      ((continuous_D (ha i) i).mul (hk.continuous.comp hs))

omit [Fintype ι] in
theorem compact_kernel (A : ι → (ι → ℝ) → ℝ) (hc : HasCompactSupport k)
    (i : ι) (x : ι → ℝ) : HasCompactSupport (kernel A k i x) :=
  (compact_reflect (compact_D hc i) x).mul_left.sub (compact_reflect hc x).mul_left

theorem integral_kernel (ha : ∀ i, ContDiff ℝ 1 (A i)) (hk : ContDiff ℝ ∞ k)
    (hc : HasCompactSupport k) (i : ι) (x : ι → ℝ) : ∫ y, kernel A k i x y = 0 := by
  let p (y : ι → ℝ) := A i x - A i y
  have hp : ContDiff ℝ 1 p := contDiff_const.sub (ha i)
  have hq := c1 (smooth_reflect hk x)
  refine Eq.trans ?_ (integral_D (hp.mul hq) (compact_reflect hc x).mul_left i)
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  change kernel A k i x y = D i (fun z => p z * k (x-z)) y
  rw [D_mul (hp.differentiable one_ne_zero) (hq.differentiable one_ne_zero),
    D_reflect ((c1 hk).differentiable one_ne_zero)]
  unfold p kernel
  rw [D_sub (differentiable_const _) ((ha i).differentiable one_ne_zero)]
  simp only [D, fderiv_const_apply, zero_apply]
  ring

theorem error_eq (ha : ∀ i, ContDiff ℝ 1 (A i)) (hf : LocallyIntegrable f volume)
    (hk : ContDiff ℝ ∞ k) (hc : HasCompactSupport k) (i : ι) (x : ι → ℝ) :
    error A f k i x = ∫ z, (f (x-z) - f x) * kernel A k i x (x-z) := by
  have hd := (smooth_D hk i).continuous
  have hK := compact_D hc i
  have hi := continuous_kernel ha hk i x
  have hj := compact_kernel A hc i x
  rw [integral_sub_left_eq_self (fun y => (f y - f x) * kernel A k i x y)]
  simp only [sub_mul]
  have ht : Integrable (fun y => f y * kernel A k i x y) :=
    hf.integrable_smul_right_of_hasCompactSupport hi hj
  rw [integral_sub ht ((hi.integrable_of_hasCompactSupport hj).const_mul _),
    integral_const_mul, integral_kernel ha hk hc, mul_zero, sub_zero, error,
    D_conv hf (c1 hk) hc, flux, conv, conv, conv, ← integral_const_mul]
  have hu := conv_integrable (hf.mul_continuous (ha i).continuous) hd hK x
  have hv := conv_integrable (hf.mul_continuous (continuous_D (ha i) i)) hk.continuous hc x
  rw [← integral_sub hu hv, ← integral_sub (hu.sub' hv) ((conv_integrable hf hd hK x).const_mul _)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only [kernel]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Elliptic
end
