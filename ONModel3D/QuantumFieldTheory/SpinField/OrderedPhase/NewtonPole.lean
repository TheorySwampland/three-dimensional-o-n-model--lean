/-
Copyright (c) 2026 PDEAtlas Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PDEAtlas Team
SPDX-License-Identifier: Apache-2.0

Adapted from lean-dojo/PDEAtlas, revision 31093401370ba22116568624ad96f6999631386e
PDE/Elliptic/PotentialTheory/FundamentalSolution/NewtonianDistribution.lean.
The proof uses only dimension three, a fixed pole at zero, unnormalized
angular integrals and ordinary compactly supported functions.
License and attribution in research/phase-diagram/work/PDEAtlas.
-/
module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.NewtonRadial
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.NewtonFlux
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! The derivative of the spherical mean and its radial flux combine
to give a continuous primitive at the Newtonian singularity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Newton

open Filter MeasureTheory Set Metric
open scoped Topology

variable {u : Space → ℝ}

private theorem hasDerivAt_radial_primitive (hu : ContDiff ℝ 2 u) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s => s * deriv (angular u) s + angular u s)
      (r * angular (laplacian u) r) r := by
  have h := ((hasDerivAt_inv hr.ne').mul
    (hasDerivAt_ballIntegral (continuous_laplacian hu) hr)).add
      ((differentiable_angular hu r).hasDerivAt)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [radial_flux hu hr]
    field_simp
    ring
  · filter_upwards [Ioi_mem_nhds hr] with s hs
    have hp : 0 < s := hs
    rw [Pi.add_apply,Pi.mul_apply,radial_flux hu hp]
    field_simp

private theorem integral_radial_laplacian (hu : ContDiff ℝ 2 u) {R : ℝ}
    (hR : 0 < R) (hs : tsupport u ⊆ ball 0 R) :
    (∫ r in (0 : ℝ)..(R+1), r * angular (laplacian u) r) = -(4 * Real.pi * u 0) := by
  have hc : Continuous fun r => r * deriv (angular u) r + angular u r :=
    (continuous_id.mul (continuous_deriv_angular hu)).add (continuous_angular hu.continuous)
  have hi : Continuous fun r => r * angular (laplacian u) r :=
    continuous_id.mul (continuous_angular (continuous_laplacian hu))
  have hz : angular u =ᶠ[𝓝 (R+1)] fun _ => 0 := by
    filter_upwards [Ioi_mem_nhds (show R < R+1 by linarith)] with r hr
    exact angular_vanishes hR hs (le_of_lt hr)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith) hc.continuousOn
    (fun _ hr => hasDerivAt_radial_primitive hu hr.1) (hi.intervalIntegrable _ _)]
  simp only [hz.deriv_eq,deriv_const',hz.eq_of_nhds,angular_zero,mul_zero,zero_add,zero_mul,
    zero_sub]

/-- The fundamental solution for the negative Laplacian in three dimensions. -/
theorem integral_kernel_laplacian (u : Space → ℝ) (hu : ContDiff ℝ 2 u)
    (hc : HasCompactSupport u) :
    (∫ x, kernel x * laplacian u x) = -u 0 := by
  obtain ⟨R,hR,hsub⟩ := (hc.isCompact.union (compact_laplacian hc).isCompact).isBounded.subset_ball_lt
    0 (0 : Space)
  obtain ⟨hs,ht⟩ := union_subset_iff.mp hsub
  have hr : 0 < R+1 := by linarith
  have hz (x : Space) (hx : x ∉ ball 0 (R+1)) : kernel x * laplacian u x = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (f := laplacian u)
      (fun h => hx (ball_subset_ball (by linarith : R ≤ R+1) (ht h))),mul_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  change ballIntegral (fun x => kernel x * laplacian u x) (R+1) = _
  rw [ball_kernel_laplacian u hu hc hr,integral_radial_laplacian hu hR hs]
  have := Real.pi_pos
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Newton
end
