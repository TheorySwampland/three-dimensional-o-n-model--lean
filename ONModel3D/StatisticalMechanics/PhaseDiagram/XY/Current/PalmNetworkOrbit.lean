module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.PalmNetworkAverage
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.LabelStepOrbitEvent
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! Split the signed Palm integral into finite and infinite orbits. For
the finite part, record each copy by its fixed reference endpoint. For
the infinite part, integrate the time average of the departure reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

open Filter MeasureTheory
open scoped ENNReal Topology

def infiniteRoot : Set (Network × Index) := {x | InfiniteOrbit x.1 (0,x.2)}

theorem measurableSet_infiniteRoot : MeasurableSet infiniteRoot := by
  have he : infiniteRoot = ⋃ i : Index, {ω | InfiniteOrbit ω (0,i)} ×ˢ ({i} : Set Index) := by
    ext ⟨ω,i⟩
    simp [infiniteRoot]
  rw [he]
  exact MeasurableSet.iUnion fun i =>
    (measurableSet_infiniteOrbit (0,i)).prod (measurableSet_singleton i)

theorem recenter_mem_infiniteRoot (ω : Network) (p : Address) :
    recenter ω p ∈ infiniteRoot ↔ InfiniteOrbit ω p := by
  change InfiniteOrbit (shiftNetwork p.1 ω) (0,p.2) ↔ _
  rw [infiniteOrbit_shift,moveAddress_apply,add_zero,Prod.mk.eta]

/-- The copy exists and belongs to a finite orbit. Its address is fixed
at the positive reference side, regardless of the current orientation. -/
def finiteReference (i : Index) : Set Network :=
  reference i ∩ (fun ω => Palm.reroot shiftNetwork departureStep (ω,i)) ⁻¹' infiniteRootᶜ

theorem measurableSet_finiteReference (i : Index) : MeasurableSet (finiteReference i) :=
  (measurableSet_reference i).inter
    (((Palm.measurable_reroot measurable_shiftNetwork measurable_departureStep).comp
      measurable_prodMk_right) measurableSet_infiniteRoot.compl)

theorem mem_finiteReference (ω : Network) (i : Index) :
    ω ∈ finiteReference i ↔ ω ∈ reference i ∧ ¬InfiniteOrbit ω (departure ω (0,i)) :=
  and_congr_right' (not_congr (recenter_mem_infiniteRoot ω (departure ω (0,i))))

variable {μ : Measure Network} {S : Set Network}

theorem infiniteRoot_invariant (hv : ∀ᵐ ω ∂μ, Valid ω) :
    (Palm.reroot shiftNetwork nextStep) ⁻¹' infiniteRoot =ᵐ[Palm.measure μ outgoing]
      infiniteRoot := by
  rw [eventuallyEqSet_iff,Palm.ae_measure_iff measurableSet_outgoing]
  filter_upwards [hv] with ω hω i _
  exact (recenter_mem_infiniteRoot ω (successor ω (0,i))).trans
    (infiniteOrbit_successor hω (0,i))

/-- On the infinite part of a translation-invariant event all that is
needed is the vanishing time average on its actual infinite copies. -/
theorem setIntegral_infiniteRoot_zero (hτ : ∀ z, MeasurePreserving (shiftNetwork z) μ μ)
    (hv : ∀ᵐ ω ∂μ, Valid ω) (hfin : (∑' i, μ (outgoing i)) < ∞)
    (hs : MeasurableSet S) (hS : ∀ z, shiftNetwork z ⁻¹' S = S)
    (hz : ∀ᵐ ω ∂μ, ω ∈ S → ∀ p, InfiniteOrbit ω p → HasOrbitAverage ω p 0) :
    (∫ x in (Prod.fst ⁻¹' S) ∩ infiniteRoot, rootReading x ∂Palm.measure μ outgoing) = 0 := by
  let _ := Palm.finite hfin
  let U := (Prod.fst ⁻¹' S) ∩ infiniteRoot
  have hu : MeasurableSet U := (measurable_fst hs).inter measurableSet_infiniteRoot
  have hi : (Palm.reroot shiftNetwork nextStep) ⁻¹' U =ᵐ[Palm.measure μ outgoing] U := by
    rw [show U = (Prod.fst ⁻¹' S) ∩ infiniteRoot from rfl,Set.preimage_inter,
      rooted_event_invariant hS]
    exact ae_eq_set_inter .rfl (infiniteRoot_invariant hv)
  have hlim : ∀ᵐ x ∂(Palm.measure μ outgoing).restrict U,
      Tendsto (birkhoffAverage ℝ (Palm.reroot shiftNetwork nextStep) rootReading · x)
        atTop (𝓝 0) := by
    rw [ae_restrict_iff' hu,Palm.ae_measure_iff measurableSet_outgoing]
    filter_upwards [hz] with ω hω i _ hx
    refine (hω hx.1 (0,i) hx.2).1.congr' (Eventually.of_forall fun n => ?_)
    have he := average_recenter ω (recenter_next ω) n (0,i)
    simpa only [recenter,shiftNetwork_zero] using he.symm
  rw [setIntegral_eq_of_tendsto_birkhoffAverage_ae (measurePreserving_next hτ hv)
    (integrable_rootReading hfin) hu.nullMeasurableSet hi (u := fun _ => 0) hlim,integral_zero]

/-- A signed integral over a rooted event is a series of integrals over
the corresponding reference copies. -/
theorem setIntegral_rootReading_series (hτ : ∀ z, MeasurePreserving (shiftNetwork z) μ μ)
    (hfin : (∑' i, μ (outgoing i)) < ∞) {U : Set (Network × Index)} (hu : MeasurableSet U) :
    (∫ x in U, rootReading x ∂Palm.measure μ outgoing) =
      ∑' i, ∫ ω in (fun ω => Palm.reroot shiftNetwork departureStep (ω,i)) ⁻¹' U ∩ reference i,
        rootReading (ω,i) ∂μ := by
  have ht := measurePreserving_departure hτ
  have hi := ht.integrable_comp_of_integrable (integrable_rootReading hfin)
  rw [rootReading_departure] at hi
  have hr := hi.restrict (s := (Palm.reroot shiftNetwork departureStep) ⁻¹' U)
  rw [← ht.map_eq,setIntegral_map hu measurable_rootReading.aestronglyMeasurable ht.aemeasurable]
  change (∫ x in (Palm.reroot shiftNetwork departureStep) ⁻¹' U,
    (rootReading ∘ Palm.reroot shiftNetwork departureStep) x ∂Palm.measure μ reference) = _
  rw [rootReading_departure]
  unfold Palm.measure at hr ⊢
  rw [Measure.restrict_sum_of_countable] at hr ⊢
  rw [integral_sum_measure hr]
  refine tsum_congr fun i => ?_
  rw [(measurableEmbedding_prod_mk_right i).setIntegral_map,
    Measure.restrict_restrict' (measurableSet_reference i)]
  rfl

theorem setIntegral_finiteRoot_eq_series (hτ : ∀ z, MeasurePreserving (shiftNetwork z) μ μ)
    (hfin : (∑' i, μ (outgoing i)) < ∞)
    (hs : MeasurableSet S) (hS : ∀ z, shiftNetwork z ⁻¹' S = S) :
    (∫ x in (Prod.fst ⁻¹' S) ∩ infiniteRootᶜ, rootReading x ∂Palm.measure μ outgoing) =
      ∑' i, ∫ ω in S ∩ finiteReference i, rootReading (ω,i) ∂μ := by
  rw [setIntegral_rootReading_series hτ hfin ((measurable_fst hs).inter
    measurableSet_infiniteRoot.compl)]
  refine tsum_congr fun i => ?_
  apply setIntegral_congr_set
  apply Filter.EventuallyEqSet.of_eq
  ext ω
  have he : (Palm.reroot shiftNetwork departureStep (ω,i)).1 ∈ S ↔ ω ∈ S := by
    change ω ∈ shiftNetwork (departureStep (ω,i)).1 ⁻¹' S ↔ ω ∈ S
    rw [hS]
  simp only [Set.mem_inter_iff,Set.mem_preimage,he,finiteReference]
  tauto

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end
