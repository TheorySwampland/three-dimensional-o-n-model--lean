module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.VonNeumannAlgebra.Basic
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-! The support projection of the positive part of a bounded operator. -/

public section
noncomputable section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry

open ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem range_projection_mem (D : VonNeumannAlgebra H) {A : H →L[ℂ] H}
    (hA : A ∈ D) : A.range.topologicalClosure.starProjection ∈ D := by
  apply (VonNeumannAlgebra.IsStarProjection.mem_iff isStarProjection_starProjection D).mpr
  intro Y hY
  rw [Module.End.mem_invtSubmodule, Submodule.range_starProjection]
  intro z hz
  refine closure_minimal ?_ (A.range.isClosed_topologicalClosure.preimage Y.continuous) hz
  rintro _ ⟨w, rfl⟩
  change Y (A w) ∈ A.range.topologicalClosure
  rw [← mul_apply_eq_comp, ← VonNeumannAlgebra.mem_commutant_iff.mp hY A hA,
    mul_apply_eq_comp]
  exact subset_closure ⟨Y w, rfl⟩

private theorem mul_range_projection_zero {A B : H →L[ℂ] H} (hz : B * A = 0) :
    B * A.range.topologicalClosure.starProjection = 0 := by
  have hker : A.range.topologicalClosure ≤ B.ker := by
    refine A.range.topologicalClosure_minimal ?_ B.isClosed_ker
    rintro _ ⟨w, rfl⟩
    change B (A w) = 0
    rw [← mul_apply_eq_comp, hz, zero_apply]
  ext x
  exact hker (Submodule.starProjection_apply_mem _ x)

/-- The positive part is supported on a projection in the algebra, on which the
negative part vanishes. -/
theorem sign_projection (D : VonNeumannAlgebra H) {A : H →L[ℂ] H} (hA : A ∈ D) :
    ∃ P ∈ D, IsStarProjection P ∧ P * A⁺ = A⁺ ∧ A⁺ * P = A⁺ ∧
      A⁻ * P = 0 ∧ P * A⁻ = 0 := by
  have hp : A⁺ ∈ D := by
    rw [← VonNeumannAlgebra.commutant_commutant D, VonNeumannAlgebra.mem_commutant_iff]
    intro Y hY
    have hy : Commute A Y := VonNeumannAlgebra.mem_commutant_iff.mp hY A hA
    simpa only [← CFC.posPart_def] using (hy.cfcₙ_real (·⁺)).eq.symm
  let P := A⁺.range.topologicalClosure.starProjection
  have he : IsStarProjection P := isStarProjection_starProjection
  have hpa : P * A⁺ = A⁺ := by
    ext x
    exact Submodule.starProjection_eq_self_iff.mpr (subset_closure ⟨x, rfl⟩)
  have hnp : A⁻ * P = 0 := mul_range_projection_zero (CFC.negPart_mul_posPart A)
  refine ⟨P, range_projection_mem D hp, he, hpa, ?_, hnp, ?_⟩
  · simpa only [star_mul, he.isSelfAdjoint.star_eq,
      (CFC.posPart_nonneg A).isSelfAdjoint.star_eq] using congrArg star hpa
  · simpa only [star_mul, he.isSelfAdjoint.star_eq,
      (CFC.negPart_nonneg A).isSelfAdjoint.star_eq, star_zero] using congrArg star hnp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry
