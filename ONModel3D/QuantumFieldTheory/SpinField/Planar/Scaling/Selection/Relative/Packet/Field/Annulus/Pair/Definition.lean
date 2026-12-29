module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius

/-! Use the Euclidean radius for the inner ball, the exterior and the
open annulus between them. Both boundary spheres belong to the closed pieces. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus

open QFTInfra.Foundation (Point)
open Critical.Interaction (radius)

def within (x : Point 2) (r : ℝ) : Set (Point 2) := {y | radius (y-x) ≤ r/2}

def beyond (x : Point 2) (r : ℝ) : Set (Point 2) := {y | r ≤ radius (y-x)}

def band (x : Point 2) (r : ℝ) : Set (Point 2) :=
  {y | r/2 < radius (y-x) ∧ radius (y-x) < r}

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus
end
