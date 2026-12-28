module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Pair

/-!
# Joint reflection positivity of the XY stress and magnetization

A single reciprocal mesh suffices. For any finite list of positive-time
words all fixed stencils are contained in the positive half-space once
the mesh is fine enough. The limiting inequality includes products of
different lengths and any number of stress insertions.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Scaling NonGaussian MeasureTheory Filter QFTInfra.Foundation
open QFTInfra.CFT QFTInfra.CFT.ScalarStressKernel
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Δ B : ℝ}
    {z : Spacing → Spacing} {D : Calibration} {G : ScalarStressKernel 2 (Fin 2)}

/-- The signed cubic action on each reference stencil implements both
indices of the continuum time reflection. -/
theorem ReferenceValue.positive (h : ReferenceValue ν Δ B z D G)
    (hν : IsFreeBoundaryState betaChi ν) : G.IsReflectionPositive := by
  intro n u c
  have ht := tendsto_finsetSum Finset.univ fun i _ =>
    tendsto_finsetSum Finset.univ fun j _ =>
      (Mirror.tendsto_pairing h (u i) (u j)).const_mul (c i * c j)
  exact ge_of_tendsto ht (Mirror.pairing_nonneg Δ B z D hν u c)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
