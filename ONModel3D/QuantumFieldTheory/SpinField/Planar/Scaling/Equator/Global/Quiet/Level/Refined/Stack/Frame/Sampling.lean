module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Support

/-! A marker on one supporting circle, at a controlled transverse distance
from the diameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack

open Set Metric Real
open Latitude (widths)
open Bow.Fan (Steady Chart)
open scoped RealInnerProductSpace

structure Sampling (D : ℝ) (g : Chart) (u b : ℝ) (P : ℝ → ℂ) : Prop where
  edge : ∀ r ∈ widths, P r ∈ sphere (axis g r b) (size g r b)
  motion : Steady D P
  height : ∀ r ∈ widths, |⟪normal g r, P r - g.center r⟫| ≤ D*u
  drift : Steady (D*u) (fun r => ⟪normal g r, P r - g.center r⟫)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack
end
