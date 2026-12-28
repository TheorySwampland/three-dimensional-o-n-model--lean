module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Continuum.Assembly
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Contact

/-!
# The continuum tensor from a nonzero four-spin reading

All components of the mixed kernel are computed from the same
magnetic scaling data. The independent-width limit and the Ward
identity require no measured lattice calibration.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Scaling NonGaussian MeasureTheory Filter QFTInfra.Field.CorrelationFunction
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B r : ℝ} {k m n : ℕ}

theorem tensor_of_shear_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hB : B ≠ 0) (hl : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B)) :
    IsConformalStressTensor μ K Δ B (Multiple.kernel ν z Δ B)
      (magneticInsertion K Δ B) := by
  have hs := Multiple.kernel_splitting hν hS h ht B
  have hm := Multiple.kernel_spin B hν hS h
  have hc := Multiple.conformal hν hS h ht B
  exact tensor_of_splitting h hm hc hs (insertion_of_point_splitting hν hS h hm hc hs)
    (ward_of_shear_limit hν hS h hm hc hs hB hl)

theorem tensor_of_nonzero_shear (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hB : sInf (shearSquare (K 4) Δ '' Set.Ioo 0 1) ≠ 0) :
    ∃ B G T, IsConformalStressTensor μ K Δ B G T :=
  ⟨_, _, _, tensor_of_shear_limit hν hS h ht hB (Shear.square_tendsto hν hS h)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
