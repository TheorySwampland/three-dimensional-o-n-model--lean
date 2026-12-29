module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Result

/-! # Independent lattice point splittings of the current -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting

open QFTInfra.Field.CorrelationFunction
open Critical Critical.Interaction NonGaussian Scaling MeasureTheory Filter

/-- In the unit of the measured current, moving spin pairs at all
intermediate lengths give the same mixed limits. For a single insertion
one has local L^(12/11) convergence through magnetic coincidences. -/
theorem current_point_splitting
    (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (z : Spacing → Spacing) (μ : FieldLaw 2) (M : MomentFamily 2)
    (W : JointDistribution 2 (Fin 2)) (K : Kernel 2) (Δ : ℝ)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (C B : ℝ) (G : Mixed) (L : Insertion)
    (hJ : IsLatticeCurrent ν S z μ K Δ C G L) (hB : SpinPairMeasurement ν K Δ C B G) :
    (∀ ξ : Site, ξ ≠ 0 → 0 < twoPoint ν ξ) ∧
    (∀ᶠ n in atTop, 0 < axialCoefficient ν 0 n) ∧
    HasMixedLimit ν z G ∧ HasStrongLimit ν z K Δ B G :=
  current_point_splitting_of_nine ν S hν hS z μ M W K Δ h C B G L hJ hB
    (Scaling.Equator.Window.Ramp.Shell.nine_free hν)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting
end
