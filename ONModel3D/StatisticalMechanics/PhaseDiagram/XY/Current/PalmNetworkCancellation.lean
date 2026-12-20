module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.PalmNetworkLaw
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.PalmNetworkOrbit

/-! The two remaining cancellations in the energy identity have different
inputs. A finite loop can be reversed on its own sector. The infinite part
uses the time average on the invariant event under consideration. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

open Filter MeasureTheory
open scoped ENNReal

variable {μ : Measure Network} {S : Set Network} {β : ℝ}

/-- A measure-preserving reversal on a fixed sector cancels its signed reading. -/
theorem setIntegral_zero_of_reading_flip {i : Index} {T : Network → Network}
    (ht : MeasurePreserving T (μ.restrict S) (μ.restrict S))
    (hneg : ∀ᵐ ω ∂μ.restrict S, rootReading (T ω,i) = -rootReading (ω,i)) :
    (∫ ω in S, rootReading (ω,i) ∂μ) = 0 := by
  have hm : Measurable (fun ω => rootReading (ω,i)) :=
    measurable_rootReading.comp measurable_prodMk_right
  have he := integral_map ht.aemeasurable hm.aestronglyMeasurable
  rw [ht.map_eq] at he
  have h : (∫ ω in S, rootReading (ω,i) ∂μ) = -(∫ ω in S, rootReading (ω,i) ∂μ) :=
    he.trans ((integral_congr_ae hneg).trans (integral_neg _))
  exact eq_zero_of_neg_eq h.symm

/-- One can reverse separately on each member of a countable measurable
partition of a reference copy's finite-orbit event. -/
theorem setIntegral_finiteReference_zero_of_partition [IsFiniteMeasure μ] {i : Index}
    {κ : Type*} [Countable κ] (D : κ → Set Network)
    (hd : ∀ k, MeasurableSet (D k)) (hdis : Pairwise (Function.onFun Disjoint D))
    (hcover : S ∩ finiteReference i = ⋃ k, D k)
    (hflip : ∀ k, ∃ T : Network → Network,
      MeasurePreserving T (μ.restrict (D k)) (μ.restrict (D k)) ∧
      ∀ᵐ ω ∂μ.restrict (D k), rootReading (T ω,i) = -rootReading (ω,i)) :
    (∫ ω in S ∩ finiteReference i, rootReading (ω,i) ∂μ) = 0 := by
  have hi : Integrable (fun ω => rootReading (ω,i)) μ := by
    refine Integrable.of_bound (measurable_rootReading.comp
      measurable_prodMk_right).aestronglyMeasurable 1 ?_
    exact Eventually.of_forall fun ω => by rw [Real.norm_eq_abs,abs_rootReading]
  have hzero (k) : (∫ ω in D k, rootReading (ω,i) ∂μ) = 0 := by
    obtain ⟨T,ht,hneg⟩ := hflip k
    exact setIntegral_zero_of_reading_flip ht hneg
  rw [hcover,integral_iUnion hd hdis hi.integrableOn]
  simp only [hzero,tsum_zero]

/-- An event-wise energy identity. Neither cancellation is inferred from
the existence of a pair of infinite trajectories. -/
theorem setIntegral_excess_zero_of_orbits (hτ : ∀ z, MeasurePreserving (shiftNetwork z) μ μ)
    (hv : ∀ᵐ ω ∂μ, Valid ω) (hfin : (∑' i, μ (outgoing i)) < ∞)
    (hs : MeasurableSet S) (hS : ∀ z, shiftNetwork z ⁻¹' S = S)
    (hc : ∀ i, (∫ ω in S ∩ finiteReference i, rootReading (ω,i) ∂μ) = 0)
    (hz : ∀ᵐ ω ∂μ, ω ∈ S → ∀ p, InfiniteOrbit ω p → HasOrbitAverage ω p 0) :
    (∫ ω in S, excess 0 (readPair ω.1) ∂μ) = 0 := by
  rw [← setIntegral_rootReading hτ hfin hs hS,
    ← integral_add_compl measurableSet_infiniteRoot (integrable_rootReading hfin).restrict,
    Measure.restrict_restrict measurableSet_infiniteRoot,
    Measure.restrict_restrict measurableSet_infiniteRoot.compl,
    Set.inter_comm infiniteRoot,Set.inter_comm infiniteRootᶜ,
    setIntegral_infiniteRoot_zero hτ hv hfin hs hS hz,
    setIntegral_finiteRoot_eq_series hτ hfin hs hS]
  simp only [hc,tsum_zero,add_zero]

/-- The integral in the ordered branch is over the multiple-orbit event.
Its probability is not assumed to be one. -/
theorem networkLaw_multiple_excess_zero (hβ : 0 ≤ β)
    (hc : ∀ i, (∫ ω in {ω | MultipleInfinite ω} ∩ finiteReference i,
      rootReading (ω,i) ∂(networkLaw hβ).toMeasure) = 0)
    (hz : ∀ᵐ ω ∂(networkLaw hβ).toMeasure, MultipleInfinite ω →
      ∀ p, InfiniteOrbit ω p → HasOrbitAverage ω p 0) :
    (∫ ω in {ω | MultipleInfinite ω}, excess 0 (readPair ω.1) ∂(networkLaw hβ).toMeasure) = 0 :=
  setIntegral_excess_zero_of_orbits (networkLaw_stationary hβ) (networkLaw_valid hβ)
    (networkLaw_outgoing_finite hβ) measurableSet_multipleInfinite
    (fun z => Set.ext (multipleInfinite_shift z)) hc hz

/-- In the branch excluding a single infinite orbit the full integral
is controlled by the same multiple-orbit statement. -/
theorem equal_energy_of_no_single (hβ : 0 < β)
    (hn : ∀ᵐ ω ∂(networkLaw hβ.le).toMeasure, ¬SingleInfinite ω)
    (hc : ∀ i, (∫ ω in finiteReference i, rootReading (ω,i) ∂(networkLaw hβ.le).toMeasure) = 0)
    (hz : ∀ᵐ ω ∂(networkLaw hβ.le).toMeasure, MultipleInfinite ω →
      ∀ p, InfiniteOrbit ω p → HasOrbitAverage ω p 0) :
    meanBondSum (freeState β) = meanBondSum (plusState β) := by
  have h := setIntegral_excess_zero_of_orbits (networkLaw_stationary hβ.le)
    (networkLaw_valid hβ.le) (networkLaw_outgoing_finite hβ.le) MeasurableSet.univ
    (fun _ => Set.preimage_univ) (fun i => by rw [Set.univ_inter,hc])
    ((hn.and hz).mono fun _ h _ p hp => h.2 (hp.multiple_of_not_single h.1) p hp)
  rw [setIntegral_univ,(networkLaw_excess hβ.le 0).2,mul_eq_zero,or_iff_right hβ.ne',
    sub_eq_zero] at h
  exact h.symm

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end
