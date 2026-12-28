module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Flow.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Flow.Increment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Flow.Fourth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Period

/-!
# Fourth moments for the angular current at zero field
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Flow

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology


variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

/-- The limiting free state and all larger free cubes satisfy
the same fourth moment bound for the inner Gibbs prediction. -/
theorem fourth_moments (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    Fourth ν :=
  ((Period.boundedMirror hν ht).predictions hν ht).fourth hν ht

/-- A common bound for the fourth moment and the distant free prediction. -/
theorem bounds (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) : Bounds ν :=
  (Period.boundedMirror hν ht).bounds hν ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Flow
end
