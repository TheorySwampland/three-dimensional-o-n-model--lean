module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Definition.Continuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Assembly.Split
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-!
# The conserved angular current of a normalized XY scaling limit

The conclusion holds at every given conformal limit once the recovery
of magnetic cubes and boxes and the agreement of the splitting kernel with
one bond are supplied.
-/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Continuum

open QFTInfra.Field.CorrelationFunction
open Critical Critical.Interaction NonGaussian Scaling MeasureTheory
open Stress.Fixed.Construction.Displacement.Report (SingleBox)

/-- The same current implements the unit rotation on a magnetic word
and has the primary two- and three-point functions in this normalization. -/
theorem exists_conformal_current_of
    (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (z : Spacing → Spacing) (μ : FieldLaw 2) (M : MomentFamily 2)
    (W : JointDistribution 2 (Fin 2)) (K : Kernel 2) (Δ : ℝ)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hc : Recovery.CubeRecovery ν S z μ)
    (hb : SingleBox ν)
    (hA : Lattice.Replace.SingleAgrees ν z (Assembly.splitKernel K Δ)) :
    ∃ (C : ℝ) (G : Mixed) (L : Insertion), IsConformalCurrent μ K Δ C G L := by
  obtain ⟨C, _, G, L, hL, _⟩ := Assembly.current_of_parts hν hS h bounded_twist hc
    (Assembly.currentKernel_of_split hν hS h bounded_twist hb hA)
  exact ⟨C, G, L, hL.continuum⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Continuum
end
