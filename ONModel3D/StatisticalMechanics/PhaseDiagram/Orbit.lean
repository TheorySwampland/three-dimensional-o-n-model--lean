module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Reading
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Haar

/-! The orthogonal average of an ergodic Gibbs law determines its whole
orthogonal orbit. Rotations preserve both ergodicity and Gibbs extremality. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N : ℕ+} {β : ℝ} {ν μ : ProbabilityMeasure (SpinConfiguration N)}

section Rotation

variable (U V : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N)

theorem continuous_rotateLaw : Continuous (rotateLaw U) :=
  ProbabilityMeasure.continuous_map (rotateConfig U).continuous

theorem rotateLaw_trans (μ : ProbabilityMeasure (SpinConfiguration N)) :
    rotateLaw V (rotateLaw U μ) = rotateLaw (U.trans V) μ := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [rotateLaw,ProbabilityMeasure.toMeasure_map,
    Measure.map_map (rotateConfig V).measurable (rotateConfig U).measurable]
  rfl

theorem rotateLaw_symm (μ : ProbabilityMeasure (SpinConfiguration N)) :
    rotateLaw U.symm (rotateLaw U μ) = μ := by
  apply ProbabilityMeasure.toMeasure_injective
  have h : rotateConfig U.symm ∘ rotateConfig U = id := by
    funext σ
    exact (rotateConfig U).symm_apply_apply σ
  simp only [rotateLaw,ProbabilityMeasure.toMeasure_map,
    Measure.map_map (rotateConfig U.symm).measurable (rotateConfig U).measurable,h,Measure.map_id]

theorem rotateLaw_injective : Function.Injective (rotateLaw U) :=
  Function.LeftInverse.injective (rotateLaw_symm U)

theorem ergodic_rotate (h : IsErgodicGibbsState β ν) : IsErgodicGibbsState β (rotateLaw U ν) := by
  refine ⟨gibbs_rotate U h.1,stationary_rotate U h.2.1,?_⟩
  intro E hE hi
  rw [rotateLaw,ProbabilityMeasure.toMeasure_map,Measure.map_apply (rotateConfig U).measurable hE]
  apply h.2.2 _ ((rotateConfig U).measurable hE)
  intro a
  exact ae_of_ae_map (rotateConfig U).measurable.aemeasurable (hi a)

open scoped NNReal in
theorem rotate_segment {ρ : ProbabilityMeasure (SpinConfiguration N)}
    (h : ν.toMeasure ∈ openSegment ℝ≥0 μ.toMeasure ρ.toMeasure) :
    (rotateLaw U ν).toMeasure ∈
      openSegment ℝ≥0 (rotateLaw U μ).toMeasure (rotateLaw U ρ).toMeasure := by
  obtain ⟨a,b,ha,hb,hs,he⟩ := h
  refine ⟨a,b,ha,hb,hs,?_⟩
  simp only [rotateLaw,ProbabilityMeasure.toMeasure_map,← he,
    Measure.map_add _ _ (rotateConfig U).measurable,
    Measure.map_smul _ (rotateConfig U).measurable.aemeasurable]

theorem pure_rotate (hp : IsPureGibbsState β ν) : IsPureGibbsState β (rotateLaw U ν) := by
  have hg : IsGibbsState β ν := by
    obtain ⟨μ,hμ,he⟩ := hp.1
    exact ProbabilityMeasure.toMeasure_injective he ▸ (show IsGibbsState β μ from hμ)
  refine ⟨⟨_,gibbs_rotate U hg,rfl⟩,?_⟩
  rintro _ ⟨μ,hμ,rfl⟩ _ ⟨ρ,hρ,rfl⟩ hs
  have ht := rotate_segment U.symm hs
  rw [rotateLaw_symm] at ht
  apply congrArg ProbabilityMeasure.toMeasure
  apply rotateLaw_injective U.symm
  rw [rotateLaw_symm]
  exact ProbabilityMeasure.toMeasure_injective
    (hp.2 ⟨_,gibbs_rotate U.symm hμ,rfl⟩ ⟨_,gibbs_rotate U.symm hρ,rfl⟩ ht)

theorem orthogonalAverage_rotate (μ : ProbabilityMeasure (SpinConfiguration N)) :
    orthogonalAverage (rotateLaw U μ) = orthogonalAverage μ := by
  apply ext_of_observe
  intro S F
  rw [← integral_averageTest,← integral_averageTest,rotateLaw,ProbabilityMeasure.toMeasure_map,
    integral_map (rotateConfig U).measurable.aemeasurable
      (observe (averageTest F)).continuous.aestronglyMeasurable]
  exact integral_congr_ae (Eventually.of_forall fun σ =>
    averageTest_rotate F U (fun i => σ i.val))

end Rotation

theorem orbit_of_average (hμ : IsErgodicGibbsState β μ) (hν : IsErgodicGibbsState β ν)
    (he : orthogonalAverage μ = orthogonalAverage ν) :
    ∃ U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N, rotateLaw U ν = μ := by
  obtain ⟨g,hg⟩ := range_ergodic_mixture (π := uniformGroup N) (ρ := uniformGroup N)
    (continuous_group_law μ) (continuous_group_law ν)
    (fun g => ergodic_rotate (spinAction g) hμ) (fun g => ergodic_rotate (spinAction g) hν)
    he 1
  exact ⟨spinAction g,hg.trans (rotateLaw_identity μ)⟩

theorem average_eq_iff_orbit (hμ : IsErgodicGibbsState β μ) (hν : IsErgodicGibbsState β ν) :
    orthogonalAverage μ = orthogonalAverage ν ↔
      ∃ U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N, rotateLaw U ν = μ := by
  refine ⟨orbit_of_average hμ hν,?_⟩
  rintro ⟨U,rfl⟩
  exact orthogonalAverage_rotate U ν


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
