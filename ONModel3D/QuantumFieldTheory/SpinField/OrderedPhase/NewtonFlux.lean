/-
Copyright (c) 2026 PDEAtlas Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PDEAtlas Team
SPDX-License-Identifier: Apache-2.0
License https://github.com/lean-dojo/PDEAtlas/blob/31093401370ba22116568624ad96f6999631386e/LICENSE
-/

module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.NewtonFluxAngular
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.NewtonPolar
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.NewtonCutoff
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Adapted from lean-dojo/PDEAtlas at 31093401370ba22116568624ad96f6999631386e,
PDE/Analysis/Calculus/EuclideanBall.lean, lines 457–495, and
PDE/Analysis/Calculus/SphericalMean.lean, lines 60–188. At center zero in
three dimensions, the radial contraction of the gradient on a sphere
integrates to the radius times the derivative of the unnormalized angular
integral. This avoids introducing a separate normalized surface measure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Newton

open Filter MeasureTheory
open scoped Topology

variable {u : Space → ℝ}

private theorem radial_slope (u : Space → ℝ) :
    (fun x : Space => ∑ i, slope u i x * x i) = (fun x => fderiv ℝ u x x) := by
  funext x
  have h := congrArg (fderiv ℝ u x) ((EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr x)
  rw [map_sum] at h
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply,smul_eq_mul,mul_comm]
  rfl

theorem angular_radial_slope (hu : ContDiff ℝ 2 u) (r : ℝ) :
    angular (fun x => fderiv ℝ u x x) r = r * deriv (angular u) r := by
  rw [(hasDerivAt_angular hu r).deriv,angular,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ω
  rw [map_smul,smul_eq_mul]

/-- Differentiating both sides of the cutoff identity recovers the
outward flux through a positive-radius sphere. -/
theorem radial_flux (hu : ContDiff ℝ 2 u) {r : ℝ} (hr : 0 < r) :
    ballIntegral (laplacian u) r = r^2 * deriv (angular u) r := by
  have hc : Continuous (fun x => fderiv ℝ u x x) :=
    (hu.continuous_fderiv_apply (by norm_num)).comp (continuous_id.prodMk continuous_id)
  have hd : HasDerivAt (fun s => 2 * ballIntegral (fun x => fderiv ℝ u x x) s)
      (2 * r * ballIntegral (laplacian u) r) r := by
    refine (hasDerivAt_cutoff (continuous_laplacian hu) hr).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hr] with s hs
    have h := ball_cutoff (slope u) (contDiff_slope hu) (r := s) hs
    rw [radial_slope] at h
    exact h.symm
  have he := hd.unique ((hasDerivAt_ballIntegral hc hr).const_mul 2)
  rw [angular_radial_slope hu] at he
  apply mul_left_cancel₀ (show (2 : ℝ) * r ≠ 0 by positivity)
  rw [he]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Newton
end
