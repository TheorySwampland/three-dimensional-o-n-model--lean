module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Definition.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Continuum.Existence

/-! The conserved current with a common space of OS and Wightman distributions. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Continuum

open QFTInfra.Field.CorrelationFunction
open Critical Critical.Interaction NonGaussian Scaling MeasureTheory

/-- The same current implements the unit rotation on a magnetic word
and has the primary two- and three-point functions in this normalization. -/
theorem exists_conformal_current_of_joint
    (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (z : Spacing → Spacing) (μ : FieldLaw 2) (M : MomentFamily 2)
    (W : JointDistribution 2 (Fin 2)) (K : Kernel 2) (Δ : ℝ)
    (h : Planar.Joint.Limit ν S z μ M W K Δ) :
    ∃ (C : ℝ) (G : Mixed) (L : Insertion), IsConformalCurrent μ K Δ C G L :=
  exists_conformal_current ν S hν hS z μ M W K Δ h.legacy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Continuum
end
