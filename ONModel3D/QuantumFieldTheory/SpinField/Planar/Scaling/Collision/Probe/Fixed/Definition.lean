module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Definition

/-! At fixed exterior sites average the replica assignments, leaving
the additional probe words free. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe

def fixed (ν : State) (z : UnitFn) (S : Ring.Stack) (n : ℕ) (p q : List Site) :
    Projection.Reading :=
  fun P N => Odd.avg p q (fun U V => extra ν z S n U V P N)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe
end
