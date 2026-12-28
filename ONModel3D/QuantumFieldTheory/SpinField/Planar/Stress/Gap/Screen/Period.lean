module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Period.Flux
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Period.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Period.Near
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Period.Approximation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Period.Approximation.Panel

/-!
# Uniform prediction of the real angular current from bounded twist
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period

open Filter MeasureTheory
open scoped Topology


open NonGaussian

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

/-- The period is allowed to depend on the requested accuracy.
The record estimate is uniform in the transverse coefficients. -/
theorem periodicSmall (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    PeriodicSmall ν :=
  (Near.small hν ht Flux.total).periodicSmall

theorem boundedMirror (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    Flow.BoundedMirror ν :=
  ((periodicSmall hν ht).small hν ht).boundedMirror hν

theorem both (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    Flow.Both ν :=
  (boundedMirror hν ht).both hν ht

theorem clipped (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    Flow.Clipped ν :=
  (both hν ht).truncate hν ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period
end
