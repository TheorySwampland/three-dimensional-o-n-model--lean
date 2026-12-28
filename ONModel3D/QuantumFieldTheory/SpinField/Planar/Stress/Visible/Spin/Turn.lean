module
public import StressTensor.Unitarity.Speed
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-! A radial plane rotation on one primary space. The generator is
measured in physical radians. Only the derivative at zero is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Spin

open StressTensor.Unitarity Real
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Turn (J : E →ₗ[ℝ] E) where
  move : ℝ → E →ₗ[ℝ] E
  zero : ∀ v, move 0 v = v
  add : ∀ t s v, move (t+s) v = move t (move s v)
  isometry : ∀ t u v, ⟪move t u,move t v⟫ = ⟪u,v⟫
  velocity : ∀ v, HasDerivAt (fun s => move s v) (J v) 0

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Spin
end
