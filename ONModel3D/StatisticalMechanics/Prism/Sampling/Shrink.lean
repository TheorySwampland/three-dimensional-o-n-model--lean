module

public import ONModel3D.StatisticalMechanics.Prism.Sampling.Scaling
public import ONModel3D.StatisticalMechanics.Prism.Sampling.Axis
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.Algebra.GroupWithZero

/-! Shrinking a cutoff at the origin in the point-support argument,
ising-ii/prism/sampling.md, lines 95–99. The changes of scale in the
physical and frequency integrals cancel exactly. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism.Sampling

open Filter MeasureTheory Complex
open scoped Topology ContDiff

variable {ε : ℝ} {f χ : ℝ → ℂ}

theorem scaled_compact (hs : HasCompactSupport χ) (he : 0 < ε) :
    HasCompactSupport (fun t : ℝ => χ (t / ε)) := by
  simpa only [Homeomorph.mulRight₀_symm_apply, Function.comp_def, div_eq_mul_inv] using
    hs.comp_homeomorph (Homeomorph.mulRight₀ ε he.ne').symm

theorem laplace_shrink (f χ : ℝ → ℂ) (he : 0 < ε) (z : ℂ) :
    laplace (fun t => f t * χ (t / ε)) z =
      ε • laplace (fun u => f (ε * u) * χ u) (ε * z) := by
  let g (t : ℝ) := Complex.exp (z * (t : ℂ)) * (f t * χ (t / ε))
  calc
    _ = ε • ∫ u : ℝ, g (ε * u) := by
      rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr he), smul_inv_smul₀ he.ne']
      rfl
    _ = _ := by
      apply congrArg (ε • ·)
      refine integral_congr_ae (ae_of_all _ fun u => ?_)
      simp only [g, mul_div_cancel_left₀ _ he.ne', ofReal_mul]
      rw [← mul_assoc z, mul_comm z]

theorem integral_norm_axis_shrink (f χ : ℝ → ℂ) (he : 0 < ε) :
    (∫ y : ℝ, ‖laplace (fun t => f t * χ (t / ε)) (y * I)‖) =
      ∫ y : ℝ, ‖laplace (fun u => f (ε * u) * χ u) (y * I)‖ := by
  let G (y : ℝ) := ‖laplace (fun u => f (ε * u) * χ u) (y * I)‖
  calc
    _ = ∫ y : ℝ, ε * G (ε * y) := by
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [laplace_shrink f χ he, norm_smul, Real.norm_eq_abs, abs_of_pos he,
        G, ofReal_mul, mul_assoc]
    _ = _ := by
      rw [integral_const_mul, Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr he),
        smul_eq_mul, mul_inv_cancel_left₀ he.ne']

theorem tendsto_integral_norm_axis_shrink (hf : ContDiff ℝ ∞ f) (h0 : f 0 = 0)
    (hc : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ) :
    Tendsto (fun ε : ℝ => ∫ y : ℝ, ‖laplace (fun t => f t * χ (t / ε)) (y * I)‖)
      (𝓝[>] 0) (𝓝 0) := by
  have hu := ((tendsto_decayConstant_scaling hf h0 hc hs).mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi 0))).mul_const Real.pi
  rw [zero_mul] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => integral_nonneg fun _ => norm_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with ε he
  rw [integral_norm_axis_shrink f χ he]
  exact integral_norm_axis_le ((hf.comp (contDiff_const.mul contDiff_id)).mul hc) hs.mul_left

end QFTModel.ONModel3D.StatisticalMechanics.Prism.Sampling
end
