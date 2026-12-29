module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Half

/-! The complete sphere insertion is the sum of the two reflected
hemisphere insertions on the same probability space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere

open Critical
open Selection.Letter.Packet.Field.Plane (zeroMirror)

variable {μ : FieldLaw 2} {c Δ : ℝ}

def whole (hu : Stress.UnitCovariance (μ.map fun ω => c • ω) Δ) (ω : Field 2) : ℝ :=
  half hu ω + half hu (zeroMirror ω)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere
end
