module

public import ONModel3D.StatisticalMechanics.Stiffness.Predict.Gaussian
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-! The negative on-site quadratic form in the Gaussian law of real-wick.md.
It is included in the test function so the underlying scalar exchange stays unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Gaussian

open Stiffness

variable {V κ ι : Type*} [Fintype V] [Fintype κ]

def cost (B : V → Matrix κ κ ℝ) (ξ : V × κ → ℝ) : ℝ :=
  ∑ x, ∑ k, ∑ l, ξ (x,k) * B x k l * ξ (x,l)

def damp (B : V → Matrix κ κ ℝ) (ξ : V × κ → ℝ) : ℝ :=
  Real.exp (-(cost B ξ) / 2)

def tilted (B : V → Matrix κ κ ℝ) (c : ι → V × κ → ℝ) (l : V × κ → ℝ)
    (T : Finset ι) (ξ : V × κ → ℝ) : ℝ :=
  Predict.tilted c l T ξ * damp B ξ

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Gaussian
end
