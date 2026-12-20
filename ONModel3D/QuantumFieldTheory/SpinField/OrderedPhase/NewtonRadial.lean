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

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.NewtonPolar
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.NewtonFluxAngular
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-! The factor from the polar Jacobian cancels one power of the radius
in the three-dimensional Newton kernel. The formula also holds at zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Newton

open Filter MeasureTheory Set Metric
open scoped Topology

theorem locallyIntegrable_kernel : LocallyIntegrable kernel volume := by
  apply locallyIntegrable_of_norm_le_rpow (C := (4 * Real.pi)⁻¹) (α := 1)
    (by rw [finrank_euclideanSpace_fin]; norm_num)
    (by rw [finrank_euclideanSpace_fin]; norm_num)
  · filter_upwards with x
    have hn : 0 ≤ kernel x := by unfold kernel; positivity
    rw [Real.norm_of_nonneg hn,kernel,Real.rpow_neg (norm_nonneg x),Real.rpow_one,mul_inv]
  · unfold kernel
    exact (measurable_const.mul measurable_id.norm).inv.aestronglyMeasurable

theorem compact_laplacian {u : Space → ℝ} (hc : HasCompactSupport u) :
    HasCompactSupport (laplacian u) := by
  have he : laplacian u = ∑ i, fun x => slope (slope u i) i x := by
    funext x
    rw [laplacian,divField,Finset.sum_apply]
  rw [he]
  apply HasCompactSupport.finset_sum
  intro i _
  exact (hc.fderiv_apply ℝ (axis i)).fderiv_apply ℝ (axis i)

theorem angular_zero (u : Space → ℝ) : angular u 0 = (4 * Real.pi) * u 0 := by
  simp only [angular,zero_smul,integral_const,sphere_area,smul_eq_mul]

theorem angular_vanishes {u : Space → ℝ} {R : ℝ} (hR : 0 < R)
    (hu : tsupport u ⊆ ball 0 R) {r : ℝ} (hr : R ≤ r) : angular u r = 0 := by
  have he (ω : Sphere) : u (r • (ω : Space)) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro h
    have hl := mem_ball_zero_iff.mp (hu h)
    rw [norm_smul,norm_coe,mul_one,Real.norm_of_nonneg (hR.le.trans hr)] at hl
    exact (not_lt_of_ge hr) hl
  simp only [angular,he,integral_zero]

theorem radial_kernel (v : Space → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    r^2 * angular (fun x => kernel x * v x) r =
      (4 * Real.pi)⁻¹ * (r * angular v r) := by
  have hk (ω : Sphere) : kernel (r • (ω : Space)) = (4 * Real.pi * r)⁻¹ := by
    rw [kernel,norm_smul,norm_coe,mul_one,Real.norm_of_nonneg hr]
  simp only [angular,hk,integral_const_mul]
  rcases hr.eq_or_lt with he|hp
  · rw [← he]
    ring
  · rw [mul_inv]
    field_simp

theorem ball_kernel_laplacian (u : Space → ℝ) (hu : ContDiff ℝ 2 u)
    (hc : HasCompactSupport u) {R : ℝ} (hR : 0 < R) :
    ballIntegral (fun x => kernel x * laplacian u x) R =
      (4 * Real.pi)⁻¹ * ∫ r in (0 : ℝ)..R, r * angular (laplacian u) r := by
  have hi : Integrable (fun x => kernel x * laplacian u x) :=
    locallyIntegrable_kernel.integrable_smul_right_of_hasCompactSupport
      (continuous_laplacian hu) (compact_laplacian hc)
  rw [polar_ball _ hR hi.integrableOn,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le hR.le] at hr
  exact radial_kernel _ hr.1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Newton
end
