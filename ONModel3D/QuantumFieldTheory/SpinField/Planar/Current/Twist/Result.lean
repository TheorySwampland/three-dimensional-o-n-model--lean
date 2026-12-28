module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Standard
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Tests
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time

/-! Curvature of the standard cylinder at the free susceptibility threshold.
The three-scale clocks select a single price bound. On the same
critical law the two marked tests rule out a flat charge sequence,
giving the charge growth needed by the pressure comparison. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current

open MeasureTheory NonGaussian

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

/-- The two-charge mass has a positive relative growth power at every
integer radius. The ordinary powers and contact estimates refer to
this very same free state. -/
theorem Twist.contact_bounds (hν : IsFreeBoundaryState betaChi ν) :
    Scaling.Record.Contact.Bounds ν := by
  obtain ⟨α,hα,hα',h⟩ := Twist.Row.Aperture.bounds (le_refl 4)
  exact (h (Field.Time.bound le_rfl hα hα') ν hν (Twist.Row.Aperture.markedTests hν)).2

/-- A common upper bound on the transverse cross moment, multiplied by
the square of the critical inverse temperature, for every cylinder. -/
theorem bounded_twist : BoundedTwist :=
  Twist.bounded_of_contact Threshold.free_at_chi
    (Field.Time.singleRoot Threshold.free_at_chi) (Twist.contact_bounds Threshold.free_at_chi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current
end
