module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Continuum.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Result

/-! # The conserved angular current at every normalized XY scaling limit -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Continuum

open QFTInfra.Field.CorrelationFunction
open Critical Critical.Interaction NonGaussian Scaling MeasureTheory

/-- The same current implements the unit rotation on a magnetic word
and has the primary two- and three-point functions in this normalization. -/
theorem exists_conformal_current
    (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (z : Spacing → Spacing) (μ : FieldLaw 2) (M : MomentFamily 2)
    (W : JointDistribution 2 (Fin 2)) (K : Kernel 2) (Δ : ℝ)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) :
    ∃ (C : ℝ) (G : Mixed) (L : Insertion), IsConformalCurrent μ K Δ C G L :=
  exists_conformal_current_of_nine ν S hν hS z μ M W K Δ h
    (Scaling.Equator.Window.Ramp.Shell.nine_free hν)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Continuum
end
