module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum.Relative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Vanish

/-! The local vanishing theorem supplies the bounded-ratio case at the primary maximum. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid

open Critical

variable {ν : Collision.State} {S : LatticeFamily} {hS : IsRawField S} {p : RealTest}

theorem relative (b : Insertion.Base ν S hS p) (he : Dose.Budget.Eliminates ν) :
    EndpointEstimate ν S p :=
  relative_of_vanish b (Local.vanish b he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid
