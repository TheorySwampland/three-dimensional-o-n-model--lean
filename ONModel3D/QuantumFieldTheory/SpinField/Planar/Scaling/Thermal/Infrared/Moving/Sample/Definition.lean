module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Sampling
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Unit.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Flow

/-! Read a finite family of magnetic windows on the original row in component units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving

open Critical Critical.Interaction MeasureTheory Filter QFTInfra.Foundation
open scoped Topology

open Planar.Recovery.Layer.Match.Sphere renaming Row → Reading

variable {S : LatticeFamily}

def sample (hS : IsRawField S) (a z : Spacing) (X : Reading) : Observable :=
  ⟨fun σ => X.apply (Real.sqrt 2 • (z.val • S a σ)), X.continuous_apply.comp
    (((hS.continuous a).const_smul z.val).const_smul (Real.sqrt 2))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving
end
