module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Definition
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Instances.Matrix

/-! Gradients are vectors in the coordinate space of the transport problem.
The norm on that space is the sup norm, while curvature is measured by the
Euclidean dot product. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Potential

variable {ι : Type*} [Fintype ι]
local notation "E" => (ι → ℝ)

/-- The Euclidean pairing on coordinate tables as a continuous bilinear map. -/
def dotProductCLM : E →L[ℝ] E →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] E →L[ℝ] ℝ).toLinearMap.comp
      (dotProductBilin ℝ ℝ))

@[simp] theorem dotProductCLM_apply (u v : E) : dotProductCLM u v = dotProduct u v := rfl

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Potential
end
