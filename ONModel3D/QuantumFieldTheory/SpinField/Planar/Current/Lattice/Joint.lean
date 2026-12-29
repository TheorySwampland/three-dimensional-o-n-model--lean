module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Definition.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Existence

/-! The lattice current with a common space of OS and Wightman distributions. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice

open QFTInfra.Field.CorrelationFunction
open Critical Critical.Interaction NonGaussian Scaling MeasureTheory

/-- At every given normalized conformal limit, the bond and the
antisymmetric spin pair give one current with one two-point coefficient. -/
theorem exists_lattice_current_of_joint
    (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (z : Spacing → Spacing) (μ : FieldLaw 2) (M : MomentFamily 2)
    (W : JointDistribution 2 (Fin 2)) (K : Kernel 2) (Δ : ℝ)
    (h : Planar.Joint.Limit ν S z μ M W K Δ) :
    ∃ (C B : ℝ) (G : Mixed) (L : Insertion),
      IsLatticeCurrent ν S z μ K Δ C G L ∧ SpinPairMeasurement ν K Δ C B G :=
  exists_lattice_current ν S hν hS z μ M W K Δ h.legacy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice
end
