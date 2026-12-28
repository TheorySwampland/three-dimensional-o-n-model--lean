module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Definition.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Continuum.Existence

/-! Stress existence with a common space of OS and Wightman distributions. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Continuum

open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Critical Critical.Interaction NonGaussian Scaling MeasureTheory

/-- Transport the joint reconstruction while keeping all six
magnetization witnesses unchanged. -/
theorem exists_stress_tensor_of_joint
    (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (z : Spacing → Spacing) (μ : FieldLaw 2) (M : MomentFamily 2)
    (W : JointDistribution 2 (Fin 2)) (K : Kernel 2) (Δ : ℝ)
    (h : Planar.Joint.Limit ν S z μ M W K Δ) :
    ∃ (B : ℝ) (G : ScalarStressKernel 2 (Fin 2)) (T : Insertion),
      IsConformalStressTensor μ K Δ B G T :=
  exists_stress_tensor ν S hν hS z μ M W K Δ h.legacy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Continuum
end
