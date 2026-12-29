module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Move.Field

/-! Two open half-spaces separated by the halfway reflection plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane

open QFTInfra.Foundation (Point)

def above : Set (Point 2) := {x | 1/2 < x 0}

def belowPlane : Set (Point 2) := {x | x 0 < 1/2}

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane
end
