module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Scale

/-! Changing the mesh and the magnetic unit at a fixed physical radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving

open Critical Critical.Interaction MeasureTheory Filter QFTInfra.Foundation
open scoped Topology

def scaledMesh (r a : Spacing) : Spacing :=
  ⟨a.val / r.val, div_pos a.property r.property⟩

def scaledUnit (Δ : ℝ) (r z : Spacing) : Spacing :=
  ⟨r.val ^ Δ * z.val, mul_pos (Real.rpow_pos_of_pos r.property _) z.property⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving
end
