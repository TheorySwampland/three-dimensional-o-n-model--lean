/-
Copyright (c) 2026 PDEAtlas Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PDEAtlas Team
SPDX-License-Identifier: Apache-2.0

Adapted from lean-dojo/PDEAtlas at 31093401370ba22116568624ad96f6999631386e,
PDE/Elliptic/Classical/Poisson/FundamentalSolution.lean, lines 55–97.
License https://github.com/lean-dojo/PDEAtlas/blob/31093401370ba22116568624ad96f6999631386e/LICENSE

The three-dimensional version translates a real Schwartz test and changes
from product coordinates to Euclidean coordinates. It uses the explicit
coordinate trace and the volume-preserving map from Mathlib.
-/
module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.NewtonSpace
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.WardEnergyBasic
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.MeasureTheory.Group.Integral

/-! Translate the pole to the origin and identify both coordinate traces.
The physical distance in the kernel is the Euclidean norm on `Space`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open MeasureTheory QFTInfra.Foundation
open Critical (RealTest)

namespace Newton

def pullPoint (f : Point 2 → ℝ) (y : Point 2) (x : Space) : ℝ := f (x.ofLp + y)

theorem pullPoint_zero (f : Point 2 → ℝ) (y : Point 2) : pullPoint f y 0 = f y := by
  change f (0 + y) = f y
  rw [zero_add]

theorem contDiff_pullPoint (f : RealTest) (y : Point 2) :
    ContDiff ℝ 2 (pullPoint f y) :=
  (f.smooth 2).comp ((EuclideanSpace.equiv (Fin 3) ℝ).contDiff.add contDiff_const)

theorem hasCompactSupport_pullPoint {f : Point 2 → ℝ} (hf : HasCompactSupport f) (y : Point 2) :
    HasCompactSupport (pullPoint f y) :=
  (hf.comp_homeomorph (Homeomorph.addRight y)).comp_homeomorph
    (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph

theorem slope_pullPoint (f : Point 2 → ℝ) (y : Point 2) (i : Fin 3) :
    slope (pullPoint f y) i = pullPoint (fun z => fderiv ℝ f z (Pi.single i 1)) y := by
  funext x
  let A := EuclideanSpace.equiv (Fin 3) ℝ
  change fderiv ℝ ((fun z => f (z + y)) ∘ A) x (axis i) = _
  rw [A.comp_right_fderiv,fderiv_comp_add_right]
  rfl

theorem laplacian_pullPoint (f : RealTest) (y : Point 2) (x : Space) :
    laplacian (pullPoint f y) x = -negativeLaplace f (x.ofLp + y) := by
  simp only [laplacian,divField,slope_pullPoint,negativeLaplace_apply,neg_neg]
  rfl

theorem integral_pullPoint (f : Point 2 → ℝ) (y : Point 2) :
    (∫ x, pullPoint f y x) = ∫ x, f x := by
  have h : MeasurableEmbedding (@WithLp.ofLp 2 (Fin 3 → ℝ)) :=
    (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph.measurableEmbedding
  exact ((PiLp.volume_preserving_ofLp (Fin 3)).integral_comp h
    (fun x => f (x + y))).trans (integral_add_right_eq_self f y)

theorem negativeLaplace_pairing_eq (f : RealTest) (y : Point 2) :
    (∫ x : Point 2, negativeLaplace f x / (4 * Real.pi * Real.sqrt (∑ i, (x i - y i)^2))) =
      -(∫ x, kernel x * laplacian (pullPoint f y) x) := by
  rw [← integral_pullPoint _ y,← integral_neg]
  apply integral_congr_ae
  filter_upwards with x
  have hr : Real.sqrt (∑ i, ((x.ofLp + y) i - y i)^2) = ‖x‖ := by
    simp only [Pi.add_apply,add_sub_cancel_right]
    rw [← EuclideanSpace.real_norm_sq_eq x,Real.sqrt_sq (norm_nonneg _)]
  rw [pullPoint,hr,laplacian_pullPoint,kernel,mul_neg,neg_neg,div_eq_inv_mul]

end Newton
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
