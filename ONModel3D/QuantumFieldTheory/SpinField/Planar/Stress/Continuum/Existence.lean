module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Definition.Continuum
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Tensor.Residual
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Result

/-! Continuum stress for an arbitrary conformal magnetic limit.
The shear is obtained from the same four-spin kernel as the insertion. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Continuum

open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Critical Critical.Interaction NonGaussian Scaling MeasureTheory

/-- The positive spin-two coefficient, the separated tensors and
the Ward insertion belong to a single stress tensor. -/
theorem exists_stress_tensor
    (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (z : Spacing → Spacing) (μ : FieldLaw 2) (M : MomentFamily 2)
    (W : JointDistribution 2 (Fin 2)) (K : Kernel 2) (Δ : ℝ)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) :
    ∃ (B : ℝ) (G : ScalarStressKernel 2 (Fin 2)) (T : Insertion),
      IsConformalStressTensor μ K Δ B G T :=
  ⟨_, _, _, (Shear.Net.Law.tensor_of_average hν hS h Current.bounded_twist
    (Equator.Window.Ramp.Shell.average_free hν)).2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Continuum
end
