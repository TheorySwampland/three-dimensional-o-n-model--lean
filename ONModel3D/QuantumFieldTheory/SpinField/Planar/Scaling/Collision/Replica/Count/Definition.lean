module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Graph.Definition

/-! Combine two families of vertex data on the two physical layers. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica

variable {I : Type}

def sheets {α : Type} (p t : I → α) : Bool × I → α :=
  fun i => if i.1 then p i.2 else t i.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica
