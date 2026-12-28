module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Kernel.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Reflection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Polarization
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Inversion.Result

/-!
# The conformal mixed kernel at arbitrary normalization

Reflection positivity uses a common physical separation before
taking the second limit. The independent-width theorem allows an
additional point splitting against the resulting kernel.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Scaling NonGaussian MeasureTheory Filter QFTInfra.Field.CorrelationFunction
open Fixed Fixed.Construction
open Fixed.Shell.Visitor (physical width)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B r : ℝ} {k m n : ℕ}

theorem conformal (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist) (B : ℝ) :
    (kernel ν z Δ B).IsConformal (fun _ => Δ) := by
  have hL := lattice_limit hν hS h B
  have hW := width_limit hν hS h ht B
  exact Inversion.isConformal_of_splitting hν hS h (kernel_spin B hν hS h)
    (kernel_smooth hν hS h ht B) (kernel_permutes ν z Δ B)
    (Expansion.kernel_positive hν hL hW) (Expansion.kernel_polarized hL hW)
    (kernel_splitting hν hS h ht B)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple
end
