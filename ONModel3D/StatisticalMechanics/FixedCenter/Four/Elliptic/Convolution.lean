module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Elliptic.Image
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution

/-! Regularization of a locally integrable function by a smooth test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Elliptic

open MeasureTheory ContinuousLinearMap
open scoped ContDiff Convolution

variable {ι : Type} [Fintype ι] {f k : (ι → ℝ) → ℝ}

def conv (f k : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ := ∫ y, f y * k (x-y)

theorem conv_eq (f k : (ι → ℝ) → ℝ) :
    conv f k = (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] k) := rfl

theorem conv_swap (f k : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    conv f k x = ∫ z, f (x-z) * k z := by
  rw [conv_eq, convolution_mul_swap]

theorem conv_integrable (hf : LocallyIntegrable f volume) (hk : Continuous k)
    (hc : HasCompactSupport k) (x : ι → ℝ) :
    Integrable (fun y => f y * k (x-y)) :=
  hc.convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ) hf hk x

theorem smooth_conv (hf : LocallyIntegrable f volume) (hk : ContDiff ℝ ∞ k)
    (hc : HasCompactSupport k) : ContDiff ℝ ∞ (conv f k) :=
  hc.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hf hk

theorem D_conv [DecidableEq ι] (hf : LocallyIntegrable f volume) (hk : ContDiff ℝ 1 k)
    (hc : HasCompactSupport k) (i : ι) (x : ι → ℝ) :
    D i (conv f k) x = conv f (D i k) x := by
  rw [D, conv_eq, (hc.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    hf hk x).fderiv, convolution_precompR_apply _ hf (hc.fderiv ℝ)
      (hk.continuous_fderiv one_ne_zero)]
  rfl

omit [Fintype ι] in
theorem compact_reflect (hc : HasCompactSupport k) (x : ι → ℝ) :
    HasCompactSupport (fun z => k (x-z)) :=
  hc.comp_homeomorph (Homeomorph.subLeft x)

theorem smooth_reflect (hk : ContDiff ℝ ∞ k) (x : ι → ℝ) :
    ContDiff ℝ ∞ (fun z => k (x-z)) :=
  hk.comp (contDiff_const.sub contDiff_id)

theorem D_reflect_mul [DecidableEq ι] (hf : ContDiff ℝ 1 f) (hk : ContDiff ℝ ∞ k)
    (i : ι) (x y : ι → ℝ) :
    D i (fun z => f z * D i (fun t => k (x-t)) z) y =
      f y * D i (D i k) (x-y) - D i f y * D i k (x-y) := by
  have hd := (c1 hk).differentiable one_ne_zero
  have hd' := (c1 (smooth_D hk i)).differentiable one_ne_zero
  have he : D i (fun t => k (x-t)) = -(fun t => D i k (x-t)) :=
    funext fun z => D_reflect hd i x z
  rw [D_mul (hf.differentiable one_ne_zero)
    ((c1 (smooth_D (smooth_reflect hk x) i)).differentiable one_ne_zero), he]
  have hn (g : (ι → ℝ) → ℝ) : D i (-g) y = -D i g y := by
    simp only [D, fderiv_neg, neg_apply]
  rw [hn, D_reflect hd', Pi.neg_apply]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Elliptic
end
