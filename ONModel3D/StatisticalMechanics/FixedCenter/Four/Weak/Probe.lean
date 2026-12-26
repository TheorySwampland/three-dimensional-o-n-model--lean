module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Weak.Integral

/-! Smoothness and first derivatives after integrating the Gaussian kernel times
any finite product of continuous spin readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Weak

open MeasureTheory Elliptic

variable {Ω T : Type} [TopologicalSpace Ω] {S : Finset T} {Y : Ω → T → ℝ}
  {f : (S → ℝ) → Ω → ℝ}

structure Probe (S : Finset T) (Y : Ω → T → ℝ) (f : (S → ℝ) → Ω → ℝ) : Prop where
  source : Continuous Y
  continuous : Continuous (Function.uncurry f)
  derivative : ∀ ξ σ, HasFDerivAt (fun u => f u σ) (f ξ σ • gradient S (Y σ) ξ) ξ

theorem probe_phi (S : Finset T) (hY : Continuous Y) :
    Probe S Y (fun ξ σ => Noise.phi S (Y σ) ξ) where
  source := hY
  continuous := by
    have hg : Continuous (fun p : (S → ℝ) × Ω => (Y p.2, p.1)) :=
      (hY.comp continuous_snd).prodMk continuous_fst
    change Continuous (fun p : (S → ℝ) × Ω => Noise.phi S (Y p.2) p.1)
    simpa only [Function.comp_def, Function.uncurry] using (Noise.continuous_phi S).comp hg
  derivative ξ σ := derivative_phi S (Y σ) ξ

namespace Probe

variable (p : Probe S Y f)
include p

theorem mul {g : Ω → ℝ} (hg : Continuous g) : Probe S Y fun ξ σ => f ξ σ * g σ where
  source := p.source
  continuous := p.continuous.mul (hg.comp continuous_snd)
  derivative ξ σ := by
    refine ((p.derivative ξ σ).mul_const (g σ)).congr_fderiv ?_
    rw [smul_smul, mul_comm]

theorem cont (ξ : S → ℝ) : Continuous (f ξ) :=
  p.continuous.comp (continuous_const.prodMk continuous_id)

variable [MeasurableSpace Ω] [OpensMeasurableSpace Ω] [CompactSpace Ω]
  [SecondCountableTopology Ω] (ν : Measure Ω) [IsFiniteMeasure ν]

theorem integral :
    ContDiff ℝ 1 (fun ξ => ∫ σ, f ξ σ ∂ν) ∧
      ∀ ξ, HasFDerivAt (fun u => ∫ σ, f u σ ∂ν)
        (∫ σ, f ξ σ • gradient S (Y σ) ξ ∂ν) ξ := by
  have hg : Continuous fun x : (S → ℝ) × Ω =>
      f x.1 x.2 • gradient S (Y x.2) x.1 :=
    p.continuous.smul ((continuous_gradient S).comp
      ((p.source.comp continuous_snd).prodMk continuous_fst))
  exact parameter ν p.continuous hg p.derivative

theorem D_integral [DecidableEq T] (i : S) (ξ : S → ℝ) :
    D i (fun u => ∫ σ, f u σ ∂ν) ξ = -(∫ σ, (ξ i - Y σ i) * f ξ σ ∂ν) := by
  have hg : Continuous fun σ => f ξ σ • gradient S (Y σ) ξ :=
    (p.cont ξ).smul ((continuous_gradient S).comp (p.source.prodMk continuous_const))
  have hi := hg.integrable_of_hasCompactSupport (μ := ν) (.of_compactSpace _)
  rw [D, ((p.integral ν).2 ξ).fderiv, ContinuousLinearMap.integral_apply hi, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  simp only [smul_apply, smul_eq_mul, gradient_single]
  ring

end Probe

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Weak
end
