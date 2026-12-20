module

public import ONModel3D.StatisticalMechanics.LeeYang.PartialExp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Directional insertions and passage to the single-site integral in
continuity/cone-source.md, lines 105–113. The compact derivative bound
follows the argument in PhaseDiagram.Length.AngularDerivative. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open Filter MeasureTheory
open scoped Topology

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] {W X Y : Ω → ℂ}

theorem hasDerivAt_partial_integral (hW : Continuous W) (hX : Continuous X) (hY : Continuous Y)
    (m k : ℕ) :
    HasDerivAt (fun t : ℝ => ∫ ω, W ω * partialExp m k (X ω + (t : ℂ) * Y ω) ∂μ)
      (∫ ω, Y ω * W ω * partialExp m (k+1) (X ω) ∂μ) 0 := by
  let Z (t : ℝ) (ω : Ω) := X ω + (t : ℂ) * Y ω
  let F (t : ℝ) (ω : Ω) := W ω * partialExp m k (Z t ω)
  let D (t : ℝ) (ω : Ω) := Y ω * W ω * partialExp m (k+1) (Z t ω)
  have hZ : Continuous Z.uncurry := (hX.comp continuous_snd).add
    ((Complex.continuous_ofReal.comp continuous_fst).mul (hY.comp continuous_snd))
  have hF (t : ℝ) : Continuous (F t) := hW.mul ((continuous_partialExp m k).comp
    (hZ.comp (continuous_const.prodMk continuous_id)))
  have hD : Continuous D.uncurry := ((hY.mul hW).comp continuous_snd).mul
    ((continuous_partialExp m (k+1)).comp hZ)
  have hd (t : ℝ) (ω : Ω) : HasDerivAt (fun r => F r ω) (D t ω) t := by
    have hz : HasDerivAt (fun r => Z r ω) (Y ω) t := by
      simpa only [Complex.ofReal_one, one_mul] using
        (((hasDerivAt_id' t).ofReal_comp.mul_const (Y ω)).const_add (X ω))
    have h := ((hasDerivAt_partialExp m k (Z t ω)).comp t hz).const_mul (W ω)
    simpa only [F, D, Function.comp_apply, mul_assoc, mul_comm, mul_left_comm] using h
  obtain ⟨M,hM⟩ := ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
    (isCompact_univ (X := Ω))).exists_bound_of_continuousOn hD.continuousOn
  have hD₀ : Continuous (D 0) := hD.comp (continuous_const.prodMk continuous_id)
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := F) (F' := D)
    (x₀ := (0 : ℝ)) (s := Set.Icc (-1) 1) (bound := fun _ => M)
    (Icc_mem_nhds (neg_lt_zero.mpr one_pos) one_pos)
    (Eventually.of_forall fun t => (hF t).aestronglyMeasurable)
    ((hF 0).integrable_of_hasCompactSupport (.of_compactSpace _)) hD₀.aestronglyMeasurable
    (Eventually.of_forall fun ω t ht => hM (t,ω) ⟨ht,Set.mem_univ _⟩)
    (integrable_const _) (Eventually.of_forall fun ω t _ => hd t ω)).2
  simpa only [F, D, Z, Complex.ofReal_zero, zero_mul, add_zero] using h

theorem tendsto_partial_integral (hW : Continuous W) (hX : Continuous X) (k : ℕ) :
    Tendsto (fun m => ∫ ω, W ω * partialExp m k (X ω) ∂μ) atTop
      (𝓝 (∫ ω, W ω * Complex.exp (X ω) ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun ω => ‖W ω‖ * Real.exp ‖X ω‖)
    (fun m => (hW.mul ((continuous_partialExp m k).comp hX)).aestronglyMeasurable)
    ((hW.norm.mul hX.norm.rexp).integrable_of_hasCompactSupport (.of_compactSpace _))
    (fun m => Eventually.of_forall fun ω => ?_)
    (Eventually.of_forall fun ω => (tendsto_partialExp k (X ω)).const_mul (W ω))
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_partialExp_le m k (X ω)) (norm_nonneg _)

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
end
