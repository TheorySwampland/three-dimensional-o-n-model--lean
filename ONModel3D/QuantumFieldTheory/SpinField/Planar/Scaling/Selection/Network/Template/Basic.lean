module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Radial.System

/-! Finite magnetic templates with all insertions in a prescribed annulus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Template

open Critical QFTInfra.Foundation Stress Stress.Insertion.Radial
open Equator.Rigid (normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)

/-- The point states of words supported in the open annulus. -/
def annulus (Q : FieldLaw 2) (Δ a b : ℝ) : Set (space Q Δ) :=
  {v | ∃ w : Word, (∀ i, a < radius (w.point i) ∧ radius (w.point i) < b) ∧
    v = vector (magneticExtension (normalizedKernel Q)) Δ w}

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Template
end
