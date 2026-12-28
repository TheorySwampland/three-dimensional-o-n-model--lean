module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Period
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure

/-!
# The annular pressure and the singlet pair test

Periodic comparison bounds the wall current on both the infinite
lattice and finite free cubes. The same one-box test then gives
the annular field for the selected conformal scaling limit.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen

open Critical NonGaussian MeasureTheory Scaling
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction.Displacement.Report (SingleBox)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}

theorem matching (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hs : SingleBox ν) : Matching ν :=
  matching_of_clipped hν hS h ht hs (Period.clipped hν ht)

theorem pressure (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hs : SingleBox ν) : Pressure.Small ν :=
  (matching hν hS h ht hs).pressure hν ht

theorem pairTest (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hs : SingleBox ν) : PairTest ν z :=
  (pressure hν hS h ht hs).pairTest hν hS h ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen
end
