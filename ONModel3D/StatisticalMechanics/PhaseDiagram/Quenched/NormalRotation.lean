module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! Orthogonal change of variables in the Gaussian integral of
continuity/quenched.md, lines 66–71. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched

open MeasureTheory ProbabilityTheory

noncomputable abbrev gamma (I : Type*) [Fintype I] : Measure (I → ℝ) :=
  Measure.pi (fun _ : I => gaussianReal 0 1)

variable {I : Type*} [Fintype I] (U : EuclideanSpace ℝ I ≃ₗᵢ[ℝ] EuclideanSpace ℝ I)

theorem measurePreserving_normalRotation :
    MeasurePreserving (fun z : I → ℝ => (U (WithLp.toLp 2 z)).ofLp) (gamma I) (gamma I) := by
  let L := (PiLp.homeomorph 2 (fun _ : I => ℝ)).symm.toMeasurableEquiv
  have hL : MeasurePreserving L (gamma I) (stdGaussian (EuclideanSpace ℝ I)) :=
    ⟨L.measurable, map_pi_eq_stdGaussian⟩
  have hU : MeasurePreserving U (stdGaussian (EuclideanSpace ℝ I))
      (stdGaussian (EuclideanSpace ℝ I)) := ⟨U.continuous.measurable, stdGaussian_map U⟩
  exact (hL.symm L).comp (hU.comp hL)

private theorem embedding_normalRotation :
    MeasurableEmbedding (fun z : I → ℝ => (U (WithLp.toLp 2 z)).ofLp) := by
  let L := PiLp.homeomorph 2 (fun _ : I => ℝ)
  exact ((L.symm.trans U.toHomeomorph).trans L).measurableEmbedding

theorem integral_normalRotation (F : (I → ℝ) → ℝ) :
    (∫ z, F (U (WithLp.toLp 2 z)).ofLp ∂gamma I) = ∫ z, F z ∂gamma I :=
  (measurePreserving_normalRotation U).integral_comp (embedding_normalRotation U) F

theorem integrable_normalRotation_iff (F : (I → ℝ) → ℝ) :
    Integrable (fun z => F (U (WithLp.toLp 2 z)).ofLp) (gamma I) ↔ Integrable F (gamma I) :=
  (measurePreserving_normalRotation U).integrable_comp_emb (embedding_normalRotation U) (g := F)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched
end
