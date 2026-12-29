module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Ring.Grid.Mask.Definition

/-! Each change of colour picks a signed interface of the centre cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Ring.Grid

def mark (e : Bool) : ℤ := if e then 1 else -1

def turn (p : ℤ → Prop) (e : Bool) : Prop := ¬ (p 0 ↔ p (mark e))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Ring.Grid
end
