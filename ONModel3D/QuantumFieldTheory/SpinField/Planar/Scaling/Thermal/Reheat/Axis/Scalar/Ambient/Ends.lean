module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Calm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Contact.Available
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Contact.Diagonal
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Standard

/-! Use the contact estimates at the same heated profile to choose each endpoint mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Filter MeasureTheory

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}

theorem calm_ends (htw : Current.BoundedTwist) (hS : IsRawField S) : CalmEnds ν S p := by
  obtain ⟨_,hη,_,hc,_,hC,hg⟩ := Length.Remote.growth htw
  intro u Q P h hT hz hl η c C hg' hc' ho Y hY
  exact Axis.Surface.Contact.diagonal hS h hT zero_le_one hz hl hg' hc' ho hY
    (Axis.Surface.Contact.available htw hS hg hη hc hC)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
end
