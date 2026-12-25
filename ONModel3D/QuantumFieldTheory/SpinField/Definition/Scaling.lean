module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Definition

/-!
# Lattice units, scaling and joint reconstruction

These conditions apply both at the onset of bulk order and at divergence
of the free susceptibility. They require no identification of the two states.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open Filter MeasureTheory QFTInfra.Foundation QFTInfra.OsterwalderSchraderAxiom QFTInfra.WightmanAxiom
open scoped InnerProductSpace Topology

variable {N : ℕ+}

namespace Interaction

/-- Joint invariance of the continuum law under internal orthogonal
transformations, acting on the vector tests. -/
def OrthogonalLaw (μ : FieldLaw N) : Prop :=
  ∀ U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N,
    let R : SpinTest N →L[ℝ] SpinTest N :=
      SchwartzMap.postcompCLM U.toContinuousLinearEquiv.toContinuousLinearMap
    μ.map (fun ω => ω.comp R) = μ

/-- Pulling a test back by x ↦ r x includes a volume factor of r⁻³
in the corresponding field law. -/
def Scales (μ : FieldLaw N) (Δ : ℝ) : Prop :=
  ∀ r : Spacing,
    let D : Point 2 ≃L[ℝ] Point 2 := ContinuousLinearEquiv.smulLeft (Units.mk0 r.val r.property.ne')
    let pull : SpinTest N →L[ℝ] SpinTest N := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ D
    μ.map (fun ω => ω.comp pull) = μ.map (fun ω => r.val ^ (Δ - 3) • ω)

/-- The full Schwinger moments belong to this law. Their OS reconstruction
is a single centered multiplet of spacetime scalars. -/
def Reconstructs (μ : FieldLaw N) (S : MomentFamily N)
    (W : JointDistribution 2 (Fin N)) : Prop :=
  RepresentsMoments μ S ∧ IsOSMultiplet S ∧ IsJointWickPair S W ∧
    IsWightmanMultiplet W ∧ ∀ i : Fin N, W 1 (fun _ => i) = 0

end Interaction
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
