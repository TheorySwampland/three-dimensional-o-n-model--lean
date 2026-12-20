module

public import ONModel3D.StatisticalMechanics.Prism.Sampling.Decay
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Scaling a test vanishing at zero in the point-support argument,
ising-ii/prism/sampling.md, lines 95–99. Both terms of the decay
constant have a common compact support for all scale parameters. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism.Sampling

open Filter MeasureTheory
open scoped Topology ContDiff

private theorem smooth_deriv_right {G : ℝ → ℝ → ℂ} (hG : ContDiff ℝ ∞ G.uncurry) :
    ContDiff ℝ ∞ (Function.uncurry fun e => deriv (G e)) := by
  have hd : ContDiff ℝ ∞ (Function.uncurry fun p : ℝ × ℝ => G p.1) :=
    hG.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  exact hd.fderiv_apply contDiff_snd (contDiff_const (c := (1 : ℝ))) (by simp)

private theorem continuous_mass {G : ℝ → ℝ → ℂ} {K : Set ℝ}
    (hG : Continuous G.uncurry) (hK : IsCompact K) (hs : ∀ e, tsupport (G e) ⊆ K) :
    Continuous (fun e => ∫ u, ‖G e u‖) := by
  refine continuousOn_univ.mp (continuousOn_integral_of_compact_support
    (f := fun e u => ‖G e u‖) hK hG.norm.continuousOn ?_)
  intro e u _ hu
  rw [image_eq_zero_of_notMem_tsupport (fun h => hu (hs e h)), norm_zero]

variable {f χ : ℝ → ℂ}

theorem continuous_decayConstant_scaling (hf : ContDiff ℝ ∞ f)
    (hc : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ) :
    Continuous (fun ε : ℝ => decayConstant (fun u => f (ε * u) * χ u)) := by
  let G (ε u : ℝ) := f (ε * u) * χ u
  have hG : ContDiff ℝ ∞ G.uncurry :=
    (hf.comp (contDiff_fst.mul contDiff_snd)).mul (hc.comp contDiff_snd)
  have hd := smooth_deriv_right (smooth_deriv_right hG)
  have hsub (ε : ℝ) : tsupport (G ε) ⊆ tsupport χ := tsupport_mul_subset_right
  exact (continuous_mass hG.continuous hs hsub).add (continuous_mass hd.continuous hs
    (fun ε => tsupport_deriv_subset.trans (tsupport_deriv_subset.trans (hsub ε))))

theorem tendsto_decayConstant_scaling (hf : ContDiff ℝ ∞ f) (h0 : f 0 = 0)
    (hc : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ) :
    Tendsto (fun ε : ℝ => decayConstant (fun u => f (ε * u) * χ u)) (𝓝 0) (𝓝 0) := by
  have ht := (continuous_decayConstant_scaling hf hc hs).tendsto 0
  simpa [decayConstant, h0] using ht

end QFTModel.ONModel3D.StatisticalMechanics.Prism.Sampling
end
