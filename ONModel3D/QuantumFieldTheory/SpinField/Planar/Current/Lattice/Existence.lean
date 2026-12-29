module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Result

/-! # The XY angular current from the nearest-neighbor bond

Only the last theorem has a hypothesis: the magnetic limit with its
classification. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice

open QFTInfra.Field.CorrelationFunction
open Critical Critical.Interaction NonGaussian Scaling MeasureTheory

/-- At every given normalized conformal limit, the bond and the
antisymmetric spin pair give one current with one two-point coefficient. -/
theorem exists_lattice_current
    (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (z : Spacing → Spacing) (μ : FieldLaw 2) (M : MomentFamily 2)
    (W : JointDistribution 2 (Fin 2)) (K : Kernel 2) (Δ : ℝ)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) :
    ∃ (C B : ℝ) (G : Mixed) (L : Insertion),
      IsLatticeCurrent ν S z μ K Δ C G L ∧ SpinPairMeasurement ν K Δ C B G :=
  exists_lattice_current_of_nine ν S hν hS z μ M W K Δ h
    (Scaling.Equator.Window.Ramp.Shell.nine_free hν)

/-- Starting from the model alone, the free state, the normalized
magnetic CFT, its classification of all competing limits and the current
arise together once the magnetic limit is given. -/
theorem exists_critical_xy_current_of_limit (hm : HasMagneticLimit) :
    0 < betaChi ∧
    ∃ (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily),
      IsFreeBoundaryState betaChi ν ∧ IsRawField S ∧
      ∃ (z : Spacing → Spacing) (μ : FieldLaw 2) (M : MomentFamily 2)
        (W : JointDistribution 2 (Fin 2)) (K : Kernel 2) (Δ : ℝ),
        IsConformalScalingLimit ν S z μ M W K Δ ∧ ClassifiesScalingLimits ν S z μ W Δ ∧
        ∃ (C B : ℝ) (G : Mixed) (L : Insertion),
          IsLatticeCurrent ν S z μ K Δ C G L ∧ SpinPairMeasurement ν K Δ C B G :=
  exists_critical_xy_current_of_nine hm fun _ hν =>
    Scaling.Equator.Window.Ramp.Shell.nine_free hν

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice
end
