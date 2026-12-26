module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Elliptic.Convolution

/-! The regularized flux is divergence-free. The weak equation is only
used on translates of a compactly supported kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Elliptic

open MeasureTheory
open scoped ContDiff

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → (ι → ℝ) → ℝ}
  {f k : (ι → ℝ) → ℝ}

def flux (A : ι → (ι → ℝ) → ℝ) (f k : (ι → ℝ) → ℝ) (i : ι) (x : ι → ℝ) : ℝ :=
  conv (fun y => f y * A i y) (D i k) x - conv (fun y => f y * D i (A i) y) k x

theorem smooth_flux (ha : ∀ i, ContDiff ℝ 1 (A i)) (hf : LocallyIntegrable f volume)
    (hk : ContDiff ℝ ∞ k) (hc : HasCompactSupport k) (i : ι) :
    ContDiff ℝ ∞ (flux A f k i) :=
  (smooth_conv (hf.mul_continuous (ha i).continuous) (smooth_D hk i) (compact_D hc i)).sub
    (smooth_conv (hf.mul_continuous (continuous_D (ha i) i)) hk hc)

theorem D_flux (ha : ∀ i, ContDiff ℝ 1 (A i)) (hf : LocallyIntegrable f volume)
    (hk : ContDiff ℝ ∞ k) (hc : HasCompactSupport k) (i : ι) (x : ι → ℝ) :
    D i (flux A f k i) x =
      ∫ y, f y * D i (fun z => A i z * D i (fun t => k (x-t)) z) y := by
  have h1 := hf.mul_continuous (ha i).continuous
  have h2 := hf.mul_continuous (continuous_D (ha i) i)
  have h3 := smooth_D hk i
  have h4 := compact_D hc i
  have hu := c1 (smooth_conv h1 h3 h4)
  have hv := c1 (smooth_conv h2 hk hc)
  unfold flux
  rw [D_sub (hu.differentiable one_ne_zero) (hv.differentiable one_ne_zero),
    D_conv h1 (c1 h3) h4, D_conv h2 (c1 hk) hc, conv, conv,
    ← integral_sub (conv_integrable h1 (smooth_D h3 i).continuous (compact_D h4 i) x)
      (conv_integrable h2 h3.continuous h4 x)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [D_reflect_mul (ha i) hk]
  ring

theorem Harmonic.div_flux (h : Harmonic A f) (ha : ∀ i, ContDiff ℝ 1 (A i))
    (hf : LocallyIntegrable f volume) (hk : ContDiff ℝ ∞ k) (hc : HasCompactSupport k)
    (x : ι → ℝ) : ∑ i, D i (flux A f k i) x = 0 := by
  have hψ := smooth_reflect hk x
  have hK := compact_reflect hc x
  have hh := h _ hψ hK
  unfold divergence at hh
  simp only [Finset.mul_sum] at hh
  rw [integral_finsetSum _] at hh
  · simpa only [D_flux ha hf hk hc] using hh
  exact fun i _ =>
    hf.integrable_smul_right_of_hasCompactSupport (continuous_D
      ((ha i).mul (c1 (smooth_D hψ i))) i) (compact_D (compact_D hK i).mul_left i)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Elliptic
end
