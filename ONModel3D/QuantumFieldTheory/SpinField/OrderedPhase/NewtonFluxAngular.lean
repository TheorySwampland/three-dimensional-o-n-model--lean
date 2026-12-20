/-
Copyright (c) 2026 PDEAtlas Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PDEAtlas Team
-/

module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.NewtonSpace
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Adapted from lean-dojo/PDEAtlas at 31093401370ba22116568624ad96f6999631386e,
PDE/Analysis/Calculus/SphericalMean.lean, lines 60–188. This version uses
three dimensions, center zero and the unnormalized angular integral.
Mathlib's dominated differentiation theorem on a compact radius interval
replaces the auxiliary parametric integral library. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Newton

open Filter MeasureTheory
open scoped Topology

variable {u : Space → ℝ}

theorem contDiff_slope (hu : ContDiff ℝ 2 u) (i : Fin 3) : ContDiff ℝ 1 (slope u i) :=
  (hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

theorem continuous_laplacian (hu : ContDiff ℝ 2 u) : Continuous (laplacian u) := by
  unfold laplacian divField
  exact continuous_finsetSum _ fun i _ =>
    ((contDiff_slope hu i).continuous_fderiv_apply one_ne_zero).comp
      (continuous_id.prodMk continuous_const)

private def radialDerivative (u : Space → ℝ) (r : ℝ) (ω : Sphere) : ℝ :=
  fderiv ℝ u (r • (ω : Space)) (ω : Space)

private theorem continuous_radialDerivative (hu : ContDiff ℝ 2 u) :
    Continuous (radialDerivative u).uncurry := by
  have hp : Continuous (fun p : ℝ × Sphere => (p.1 • (p.2 : Space), (p.2 : Space))) :=
    (continuous_fst.smul (continuous_subtypeVal.comp continuous_snd)).prodMk
      (continuous_subtypeVal.comp continuous_snd)
  exact (hu.continuous_fderiv_apply (by norm_num)).comp hp

theorem hasDerivAt_angular (hu : ContDiff ℝ 2 u) (r : ℝ) :
    HasDerivAt (angular u)
      (∫ ω : Sphere, fderiv ℝ u (r • (ω : Space)) (ω : Space)
        ∂(volume : Measure Space).toSphere) r := by
  let A (s : ℝ) (ω : Sphere) := u (s • (ω : Space))
  have hA (s : ℝ) : Continuous (A s) :=
    hu.continuous.comp ((continuous_const_smul s).comp continuous_subtypeVal)
  have hD := continuous_radialDerivative hu
  have hDr : Continuous (radialDerivative u r) :=
    hD.comp (continuous_const.prodMk continuous_id)
  have hd (s : ℝ) (ω : Sphere) : HasDerivAt (fun t => A t ω) (radialDerivative u s ω) s := by
    have hp : HasDerivAt (fun t : ℝ => t • (ω : Space)) (ω : Space) s := by
      simpa using (hasDerivAt_id s).smul_const (ω : Space)
    exact (hu.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp_hasDerivAt s hp
  have hb := (isCompact_Icc (a := r-1) (b := r+1)).prod (isCompact_univ (X := Sphere))
  obtain ⟨C,hC⟩ := hb.exists_bound_of_continuousOn hD.continuousOn
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (volume : Measure Space).toSphere) (F := A) (F' := radialDerivative u)
    (s := Set.Icc (r-1) (r+1)) (x₀ := r) (bound := fun _ => C)
    (Icc_mem_nhds (sub_lt_self _ zero_lt_one) (lt_add_one _))
    (Eventually.of_forall fun s => (hA s).aestronglyMeasurable)
    ((hA r).integrable_of_hasCompactSupport (.of_compactSpace _)) hDr.aestronglyMeasurable
    (Eventually.of_forall fun ω s hs => hC (s,ω) ⟨hs,Set.mem_univ _⟩) (integrable_const _)
    (Eventually.of_forall fun ω s _ => hd s ω)).2

theorem differentiable_angular (hu : ContDiff ℝ 2 u) : Differentiable ℝ (angular u) :=
  fun r => (hasDerivAt_angular hu r).differentiableAt

theorem continuous_deriv_angular (hu : ContDiff ℝ 2 u) : Continuous (deriv (angular u)) := by
  have he : deriv (angular u) =
      fun r => ∫ ω, radialDerivative u r ω ∂(volume : Measure Space).toSphere :=
    funext fun r => (hasDerivAt_angular hu r).deriv
  rw [he]
  simpa only [Measure.restrict_univ] using continuous_parametric_integral_of_continuous
    (μ := (volume : Measure Space).toSphere) (continuous_radialDerivative hu) isCompact_univ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Newton
end
