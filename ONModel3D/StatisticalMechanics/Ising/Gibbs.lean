module

public import ONModel3D.StatisticalMechanics.Ising.Sign
public import QFTModel.Ising3D.StatisticalMechanics.Definition.Gibbs

/-! The Boolean and one-component specifications coincide, including tests of
outside spins and arbitrary finite resampling regions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Ising

open Filter MeasureTheory
open QFTModel.ONModel3D.Ising (spinEquiv spinEquiv_apply coordinate inner_eq_mul mass)
open scoped Topology InnerProductSpace

variable {Λ S : Finset Site} {β : ℝ}

theorem decode_fill (Λ : Finset Site) (σ : SpinConfiguration 1) (η : ↥Λ → Bool) :
    configEquiv.symm (fillRegion Λ σ (patternEquiv Λ η)) =
      Ising3D.StatisticalMechanics.fillRegion Λ (configEquiv.symm σ) η := by
  funext x
  change spinEquiv.symm (fillRegion Λ σ (patternEquiv Λ η) x) = _
  by_cases h : x ∈ Λ
  · rw [fillRegion, dite_eq_left h, Ising3D.StatisticalMechanics.fillRegion, dite_eq_left h]
    exact spinEquiv.symm_apply_apply _
  · rw [fillRegion, dite_eq_right h, Ising3D.StatisticalMechanics.fillRegion, dite_eq_right h]
    rfl

theorem weight_eq_gibbsWeight (β : ℝ) (Λ : Finset Site) (σ : SpinConfiguration 1)
    (η : ↥Λ → Bool) :
    weight β Λ (fun x => (σ x).val) (patternEquiv Λ η) =
      Ising3D.StatisticalMechanics.gibbsWeight β Λ
        (Ising3D.StatisticalMechanics.fillRegion Λ (configEquiv.symm σ) η) := by
  rw [weight_fill, ← decode_fill]
  simp only [Ising3D.StatisticalMechanics.gibbsWeight, Ising3D.spinValue,
    coordinate_decode, inner_eq_mul]
  rfl

/-- Run the same continuous test after decoding the whole configuration. -/
theorem resample_eq_gibbsAverage (β : ℝ) (Λ : Finset Site) (σ : SpinConfiguration 1)
    (H : C(SpinConfiguration 1, ℝ)) (F : Ising3D.SpinConfiguration → ℝ)
    (he : ∀ τ, H τ = F (configEquiv.symm τ)) :
    resample β Λ H σ =
      Ising3D.StatisticalMechanics.gibbsAverage β Λ F (configEquiv.symm σ) := by
  rw [resample, finiteExpectation_one]
  simp only [he, decode_fill, weight_eq_gibbsWeight, Ising3D.StatisticalMechanics.gibbsAverage]

theorem continuous_of_encoded {G : Ising3D.SpinConfiguration → ℝ}
    {H : SpinConfiguration 1 → ℝ} (hc : Continuous H)
    (he : ∀ σ, H σ = G (configEquiv.symm σ)) : Continuous G := by
  have eq : G = H ∘ configEquiv := by
    funext σ
    simp only [Function.comp_apply, he, Equiv.symm_apply_apply]
  rw [eq]
  exact hc.comp continuous_encode

theorem integral_encoded (ν : ProbabilityMeasure (SpinConfiguration 1))
    {F : Ising3D.SpinConfiguration → ℝ} {H : SpinConfiguration 1 → ℝ}
    (hc : Continuous H) (he : ∀ σ, H σ = F (configEquiv.symm σ)) :
    (∫ σ, F σ ∂(lawEquiv ν).toMeasure) = ∫ τ, H τ ∂ν.toMeasure := by
  rw [integral_lawEquiv ν (continuous_of_encoded hc he)]
  exact integral_congr_ae (Eventually.of_forall fun σ => (he σ).symm)

theorem resampling_iff (ν : ProbabilityMeasure (SpinConfiguration 1)) (β : ℝ) (Λ : Finset Site)
    (H : C(SpinConfiguration 1, ℝ)) (F : Ising3D.SpinConfiguration → ℝ)
    (he : ∀ σ, H σ = F (configEquiv.symm σ)) :
    ((∫ τ, H τ ∂ν.toMeasure) = ∫ τ, resample β Λ H τ ∂ν.toMeasure) ↔
    ((∫ σ, F σ ∂(lawEquiv ν).toMeasure) =
      ∫ σ, Ising3D.StatisticalMechanics.gibbsAverage β Λ F σ ∂(lawEquiv ν).toMeasure) := by
  rw [integral_encoded ν H.continuous he, integral_encoded ν (continuous_resample β Λ H)
    (fun σ => resample_eq_gibbsAverage β Λ σ H F he)]

/-- A Boolean local test need not be supplied as a continuous map. Its finite
restriction is automatically continuous in the two-point topology. -/
theorem encode_test (F : Ising3D.SpinConfiguration → ℝ) (hf : DependsOn F (S : Set Site)) :
    ∃ G : C(Pattern 1 S, ℝ), ∀ σ, observe G σ = F (configEquiv.symm σ) := by
  let f := fun η : ↥S → Bool => F (Ising3D.StatisticalMechanics.fillRegion S (fun _ => false) η)
  have hc : Continuous f := continuous_of_discreteTopology
  refine ⟨⟨f ∘ (patternEquiv S).symm, hc.comp (continuous_decode_pattern S)⟩, fun σ => ?_⟩
  apply hf
  intro x hx
  rw [Ising3D.StatisticalMechanics.fillRegion, dite_eq_left (show x ∈ S from hx)]
  rfl

theorem gibbs_iff (ν : ProbabilityMeasure (SpinConfiguration 1)) (β : ℝ) :
    IsGibbsState β ν ↔ Ising3D.StatisticalMechanics.IsGibbsState β (lawEquiv ν) := by
  constructor
  · intro h Λ S F hf
    obtain ⟨G,he⟩ := encode_test F hf
    exact (resampling_iff ν β Λ (observe G) F he).mp (h Λ S G)
  · intro h Λ S G
    let F := fun σ : Ising3D.SpinConfiguration => observe G (configEquiv σ)
    have he (σ : SpinConfiguration 1) : observe G σ = F (configEquiv.symm σ) := by
      simp only [F, Equiv.apply_symm_apply]
    apply (resampling_iff ν β Λ (observe G) F he).mpr
    apply h Λ S
    intro σ τ hστ
    apply congrArg G
    funext i
    exact congrArg spinEquiv (hστ i.val i.property)

theorem translationInvariant_iff_boolean (ν : ProbabilityMeasure (SpinConfiguration 1)) :
    IsTranslationInvariant ν ↔ Ising3D.StatisticalMechanics.IsTranslationInvariant (lawEquiv ν) := by
  have he (a : Site) : lawEquiv (translate a ν) =
      (lawEquiv ν).map (fun σ : Ising3D.SpinConfiguration => fun x => σ (a+x)) := by
    have hm : Measurable (fun σ : Ising3D.SpinConfiguration => fun x => σ (a+x)) :=
      Measurable.of_eval fun _ => measurable_pi_apply _
    apply ProbabilityMeasure.toMeasure_injective
    change (ν.toMeasure.map (shift a)).map configEquiv.symm =
      (ν.toMeasure.map configEquiv.symm).map _
    rw [Measure.map_map continuous_decode.measurable (continuous_shift a).measurable,
      Measure.map_map hm continuous_decode.measurable]
    rfl
  rw [translationInvariant_iff]
  constructor
  · intro h a
    refine ⟨Measurable.of_eval fun _ => measurable_pi_apply _, ?_⟩
    exact congrArg ProbabilityMeasure.toMeasure ((he a).symm.trans (congrArg lawEquiv (h a)))
  · intro h a
    apply lawEquiv.injective
    rw [he]
    exact ProbabilityMeasure.toMeasure_injective (h a).map_eq

end QFTModel.ONModel3D.StatisticalMechanics.Ising
end
