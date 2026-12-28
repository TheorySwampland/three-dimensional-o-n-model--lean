module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Continuum.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Result

/-!
# Criteria for a stress tensor on the prescribed magnetization field

The four-spin criterion is necessary by the normalization in the
statement. A nonzero response on just one pair of windows suffices
for the converse under the cylinder bound.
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

theorem tensor_iff_nonzero_shear (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (ht : Current.BoundedTwist) :
    (∃ B G T, IsConformalStressTensor μ K Δ B G T) ↔
      sInf (shearSquare (K 4) Δ '' Set.Ioo 0 1) ≠ 0 := by
  refine ⟨?_, tensor_of_nonzero_shear hν hS h ht⟩
  rintro ⟨B, G, T, hT⟩
  rw [tendsto_nhds_unique (Shear.square_tendsto hν hS h) hT.shear]
  exact hT.positive.ne'

theorem tensor_of_detector (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (ht : Current.BoundedTwist) {hm : Scaling.Collision.HasProducts μ} {d : ℝ}
    (u : Shear.Net.Detector hm d) (hd : d ≠ 0) :
    ∃ B G T, IsConformalStressTensor μ K Δ B G T :=
  tensor_of_nonzero_shear hν hS h ht (u.shear_positive hν hS h hd).ne'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
