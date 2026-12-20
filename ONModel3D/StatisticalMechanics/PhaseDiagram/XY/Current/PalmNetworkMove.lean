module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.PalmNetworkReference
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.LabelStepPalm

/-! Move from positive reference bonds to actual departing arrows. The
signed integral is unchanged even after restriction to a translation
invariant event of the unrooted network. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

open Filter MeasureTheory
open scoped ENNReal

theorem departure_bijOn (ω : Network) :
    Set.BijOn (Palm.move shiftNetwork departureStep ω)
      (Palm.addresses shiftNetwork reference ω) (Palm.addresses shiftNetwork outgoing ω) := by
  rw [show Palm.move shiftNetwork departureStep ω = departure ω from funext (move_departure ω)]
  apply ((departure_involutive ω).toPerm _).bijOn
  exact fun p => (mem_addresses_iff _ _).trans (departure_isAt_iff ω p)

variable {μ : Measure Network} {β : ℝ}

theorem measurePreserving_departure (hτ : ∀ z, MeasurePreserving (shiftNetwork z) μ μ) :
    MeasurePreserving (Palm.reroot shiftNetwork departureStep)
      (Palm.measure μ reference) (Palm.measure μ outgoing) :=
  Palm.measurePreserving_between hτ shiftNetwork_zero shiftNetwork_neg
    measurableSet_reference measurableSet_outgoing measurable_departureStep
    (Eventually.of_forall departure_bijOn)

theorem outgoing_mass (hτ : ∀ z, MeasurePreserving (shiftNetwork z) μ μ) :
    (∑' i, μ (outgoing i)) = ∑' i, μ (reference i) := by
  have h := (measurePreserving_departure hτ).measure_preimage MeasurableSet.univ.nullMeasurableSet
  rw [Set.preimage_univ,Palm.measure_univ,Palm.measure_univ] at h
  exact h.symm

theorem outgoing_finite_of_pairLaw (hτ : ∀ z, MeasurePreserving (shiftNetwork z) μ μ)
    (hβ : 0 ≤ β)
    (hp : MeasurePreserving (fun ω : Network => readPair ω.1) μ (pairLaw hβ).toMeasure) :
    (∑' i, μ (outgoing i)) < ∞ :=
  (outgoing_mass hτ).trans_lt (reference_finite_of_pairLaw hβ hp)

theorem integrable_rootReading (hfin : (∑' i, μ (outgoing i)) < ∞) :
    Integrable rootReading (Palm.measure μ outgoing) :=
  Palm.integrable_of_bound measurableSet_outgoing hfin measurable_rootReading
    (C := 1) (Eventually.of_forall fun _ _ _ => (abs_rootReading _).le)

theorem measurePreserving_next (hτ : ∀ z, MeasurePreserving (shiftNetwork z) μ μ)
    (hv : ∀ᵐ ω ∂μ, Valid ω) :
    MeasurePreserving (Palm.reroot shiftNetwork nextStep)
      (Palm.measure μ outgoing) (Palm.measure μ outgoing) :=
  Palm.measurePreserving_reroot hτ shiftNetwork_zero shiftNetwork_neg measurableSet_outgoing
    measurable_nextStep (hv.mono fun _ h => next_bijOn h)

theorem rooted_event_invariant {S : Set Network} (hS : ∀ z, shiftNetwork z ⁻¹' S = S)
    (δ : Network × Index → Address) :
    (Palm.reroot shiftNetwork δ) ⁻¹' (Prod.fst ⁻¹' S) = Prod.fst ⁻¹' S := by
  ext p
  change p.1 ∈ shiftNetwork (δ p).1 ⁻¹' S ↔ p.1 ∈ S
  rw [hS]

theorem total_reference_indicator (S : Set Network) (ω : Network) :
    Palm.total reference ((Prod.fst ⁻¹' S).indicator rootReading) ω =
      S.indicator (fun u => excess 0 (readPair u.1)) ω := by
  by_cases hω : ω ∈ S
  · rw [Set.indicator_of_mem hω,← total_reference]
    unfold Palm.total
    refine tsum_congr fun i => ?_
    simp [Set.indicator,hω]
  · simp [Palm.total,Set.indicator,hω]

/-- This is the unnormalised identity. It applies in particular to an
event of positive probability supporting multiple infinite trajectories. -/
theorem setIntegral_rootReading (hτ : ∀ z, MeasurePreserving (shiftNetwork z) μ μ)
    (hfin : (∑' i, μ (outgoing i)) < ∞)
    {S : Set Network} (hs : MeasurableSet S) (hS : ∀ z, shiftNetwork z ⁻¹' S = S) :
    (∫ p in Prod.fst ⁻¹' S, rootReading p ∂Palm.measure μ outgoing) =
      ∫ ω in S, excess 0 (readPair ω.1) ∂μ := by
  let U : Set (Network × Index) := Prod.fst ⁻¹' S
  have hi := (integrable_rootReading hfin).indicator (measurable_fst hs)
  have he : U.indicator rootReading ∘ Palm.reroot shiftNetwork departureStep =
      U.indicator rootReading := by
    funext p
    unfold U
    rw [Function.comp_apply,← Set.indicator_comp_right,rooted_event_invariant hS,rootReading_departure]
  rw [← integral_indicator (measurable_fst hs),← Palm.integral_total measurableSet_outgoing hi,
    ← Palm.integral_total_comp measurableSet_reference measurableSet_outgoing
      (measurePreserving_departure hτ) hi,he,← integral_indicator hs]
  exact integral_congr_ae (Eventually.of_forall (total_reference_indicator S))

theorem integral_rootReading_eq_excess (hτ : ∀ z, MeasurePreserving (shiftNetwork z) μ μ)
    (hβ : 0 ≤ β)
    (hp : MeasurePreserving (fun ω : Network => readPair ω.1) μ (pairLaw hβ).toMeasure) :
    (∫ p, rootReading p ∂Palm.measure μ outgoing) =
      ∫ p, excess 0 p ∂(pairLaw hβ).toMeasure := by
  have h := setIntegral_rootReading hτ (outgoing_finite_of_pairLaw hτ hβ hp)
    MeasurableSet.univ (fun _ => Set.preimage_univ)
  rw [Set.preimage_univ,setIntegral_univ,setIntegral_univ] at h
  rw [h,← integral_map hp.aemeasurable (measurable_excess 0).aestronglyMeasurable,hp.map_eq]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end
