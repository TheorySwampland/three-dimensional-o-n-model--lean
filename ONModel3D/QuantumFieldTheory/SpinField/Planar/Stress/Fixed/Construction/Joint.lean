module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Definition.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Existence

/-! The two fixed-template theorems for a jointly reconstructed multiplet. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Critical Critical.Interaction NonGaussian Scaling MeasureTheory

/-- The finite templates act on the same vector field under the
joint-distribution formulation of reconstruction. -/
theorem exists_lattice_stress_tensor_of_joint
    (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (z : Spacing → Spacing) (μ : FieldLaw 2) (M : MomentFamily 2)
    (W : JointDistribution 2 (Fin 2)) (K : Kernel 2) (Δ : ℝ)
    (h : Planar.Joint.Limit ν S z μ M W K Δ) :
    ∃ (B : ℝ) (G : ScalarStressKernel 2 (Fin 2)) (T : Insertion) (D : Calibration),
      IsLatticeStressTensor ν S z μ K Δ B G T D :=
  exists_lattice_stress_tensor ν S hν hS z μ M W K Δ h.legacy

/-- Both limiting constants retain all the separated and contact limits. -/
theorem exists_constant_normalization_of_joint
    (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (z : Spacing → Spacing) (μ : FieldLaw 2) (M : MomentFamily 2)
    (W : JointDistribution 2 (Fin 2)) (K : Kernel 2) (Δ : ℝ)
    (h : Planar.Joint.Limit ν S z μ M W K Δ) :
    ∃ (B : ℝ) (G : ScalarStressKernel 2 (Fin 2)) (T : Insertion) (D : Calibration)
      (l : Part → ℝ), IsLatticeStressTensor ν S z μ K Δ B G T D ∧
        HasConstantNormalization ν S z Δ B G T D l :=
  exists_constant_normalization ν S hν hS z μ M W K Δ h.legacy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
