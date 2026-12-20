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

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.NewtonPoint
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.NewtonPointPair
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.NewtonPole

/-! The Newton kernel in product coordinates inverts the negative
Laplacian at every physical point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open MeasureTheory QFTInfra.Foundation
open Critical (RealTest)

theorem integral_negativeLaplace_newton (f : RealTest) (hf : HasCompactSupport (⇑f))
    (y : Point 2) :
    (∫ x : Point 2, negativeLaplace f x / (4 * Real.pi * Real.sqrt (∑ i, (x i - y i)^2))) =
      f y := by
  rw [Newton.negativeLaplace_pairing_eq,Newton.integral_kernel_laplacian _
    (Newton.contDiff_pullPoint f y) (Newton.hasCompactSupport_pullPoint hf y),
    Newton.pullPoint_zero,neg_neg]

theorem integral_negativeLaplace_newton_pair (f g : RealTest) (hf : HasCompactSupport (⇑f)) :
    (∫ p : Point 2 × Point 2, negativeLaplace f p.1 * g p.2 /
      (4 * Real.pi * Real.sqrt (∑ i, (p.1 i - p.2 i)^2))) = ∫ y, f y * g y := by
  rw [integral_newton_pair]
  simp_rw [integral_negativeLaplace_newton f hf]

theorem integral_negativeLaplace_newton_energy (f : RealTest) (hf : HasCompactSupport (⇑f)) :
    (∫ p : Point 2 × Point 2, negativeLaplace f p.1 * negativeLaplace f p.2 /
      (4 * Real.pi * Real.sqrt (∑ i, (p.1 i - p.2 i)^2))) = gradientEnergy f :=
  (integral_negativeLaplace_newton_pair f (negativeLaplace f) hf).trans
    (integral_mul_negativeLaplace f)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
