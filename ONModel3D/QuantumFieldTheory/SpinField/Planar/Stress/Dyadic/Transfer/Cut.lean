module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Truncation

import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis
import MaximalCorrelation.Axis
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Continuity of fixed-shell measurements under orbit truncation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open StatisticalMechanics Construction
open QFTInfra.LatticeMaximalCorrelation (Normal axisReflection)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X : Observable} {r n : ℕ}

theorem tendsto_prediction_cut (hν : IsFreeBoundaryState betaChi ν)
    (hX : Measurable X) (hi : Integrable X ν.toMeasure)
    (hs : DependsOn X (box r : Set Site)) (hn : 0 < n) (hr : r ≤ n) :
    Tendsto (fun j => prediction (orbitCut X j) n) atTop (𝓝 (prediction X n)) := by
  have hf := (integrable_iff_reference hX hs (freeCube_resamples hn hr)).mpr
    ((integrable_iff_reference hX hs
      (resamplesWindow_of_gibbs (free_isGibbs hν) _)).mp hi)
  exact tendsto_prediction_of_L1 hn hX hf (orbitCut_bounded hX)
    (orbitCut_L1 hX hf)

/-- The two factors are cut at the same level. Reflection invariance
makes their uncut product integrable on the infinite-volume state. -/
theorem tendsto_mirror_cut (hν : IsFreeBoundaryState betaChi ν)
    (hX : Measurable X) (hx : MemLp X 2 ν.toMeasure) (s : ℕ) :
    Tendsto (fun j => mirror ν (orbitCut X j) s) atTop (𝓝 (mirror ν X s)) := by
  let θ := fun σ : SpinConfiguration 2 => σ ∘ axisReflection 2 (2 * s)
  have hp : MeasurePreserving θ ν.toMeasure ν.toMeasure := by
    simpa only [Normal.axis_mirror] using
      (Normal.axis 2).mirror_preserving (Threshold.reflected hν).1 (2 * s)
  have hi : Integrable (fun σ => X σ * X (θ σ)) ν.toMeasure :=
    hx.integrable_mul (hx.comp_measurePreserving hp)
  unfold mirror
  apply Tendsto.sqrt
  refine tendsto_integral_of_dominated_convergence (fun σ => |X σ * X (θ σ)|) ?_ hi.abs ?_ ?_
  · intro j
    have hm := (orbitCut_bounded hX j).1
    exact (hm.mul (hm.comp hp.measurable)).aestronglyMeasurable
  · intro j
    filter_upwards with σ
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_mul (orbitCut_bound _ _ _).1 (orbitCut_bound _ _ _).1
      (abs_nonneg _) (abs_nonneg _)
  · filter_upwards with σ
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [orbitCut_eventually X σ, orbitCut_eventually X (θ σ)] with j h1 h2
    exact congrArg₂ (· * ·) h1.symm h2.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
