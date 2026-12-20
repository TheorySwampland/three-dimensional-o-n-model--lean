module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.BlueLoopTrace
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.BlueLoopMeasure

/-! On the event of a prescribed finite trace at a reference copy, reverse
precisely that trace. Infinite departures stay unchanged. Both the whole
law and its restriction to the multiple-orbit event therefore have zero
signed contribution from finite loops. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

open Filter MeasureTheory
open scoped Topology ENNReal

namespace Loop

variable {ω : Network} {p q : Address} {D : Finset Address}
  {β : ℝ} {S : Set Network} {i : Index}

theorem trace_reverse (D : Finset Address) (ω : Network) (p : Address) :
    trace (reverse D ω) p = trace ω p := rfl

theorem infinite_reverse (he : trace ω p = (D : Set Address)) (q : Address) :
    InfiniteOrbit (reverse D ω) q ↔ InfiniteOrbit ω q := by
  by_cases hq : q ∈ D
  · have h' : trace (reverse D ω) p = (D : Set Address) := he
    exact iff_of_false (fun h => infinite_not_mem_trace h' h hq)
      (fun h => infinite_not_mem_trace he h hq)
  · change InfiniteOrbit (applyMask ω (mask D)) q ↔ _
    unfold InfiniteOrbit
    rw [isAt_applyMask_iff (mask_cross (crossClosed_trace he)),
      show mask D q = false by simp [mask,hq]]
    exact Iff.rfl

theorem multiple_reverse (he : trace ω p = (D : Set Address)) :
    MultipleInfinite (reverse D ω) ↔ MultipleInfinite ω := by
  constructor
  · rintro ⟨r,t,hr,ht,h⟩
    exact ⟨r,t,(infinite_reverse he r).mp hr,(infinite_reverse he t).mp ht,
      fun hs => h ⟨hr.1,ht.1,hs.2.2⟩⟩
  · rintro ⟨r,t,hr,ht,h⟩
    exact ⟨r,t,(infinite_reverse he r).mpr hr,(infinite_reverse he t).mpr ht,
      fun hs => h ⟨hr.1,ht.1,hs.2.2⟩⟩

def slice (S : Set Network) (i : Index) (D : Finset Address) : Set Network :=
  S ∩ reference i ∩ {ω | trace ω (0,i) = (D : Set Address)}

theorem measurableSet_slice (hs : MeasurableSet S) (i : Index) (D : Finset Address) :
    MeasurableSet (slice S i D) :=
  (hs.inter (measurableSet_reference i)).inter (measurableSet_trace _ _)

theorem pairwise_slice (S : Set Network) (i : Index) :
    Pairwise (Function.onFun Disjoint (slice S i)) := by
  intro D E h
  refine Set.disjoint_left.mpr fun ω hD hE => h ?_
  exact Finset.coe_injective (hD.2.symm.trans hE.2)

theorem union_slice (S : Set Network) (i : Index) :
    S ∩ finiteReference i = ⋃ D, slice S i D := by
  ext ω
  rw [Set.mem_inter_iff,mem_finiteReference_trace,Set.mem_iUnion]
  constructor
  · rintro ⟨hs,hr,hf⟩
    exact ⟨hf.toFinset,⟨hs,hr⟩,hf.coe_toFinset.symm⟩
  · rintro ⟨D,⟨hs,hr⟩,he⟩
    change trace ω (0,i) = (D : Set Address) at he
    exact ⟨hs,hr,he.symm ▸ D.finite_toSet⟩

theorem neg_reading (h : ω ∈ slice S i D) :
    rootReading (reverse D ω,i) = -rootReading (ω,i) := by
  have he : trace ω (0,i) = (D : Set Address) := h.2
  have hp : (0,i) ∈ D := by
    have hx := self_mem_trace ω (0,i)
    rw [he] at hx
    exact hx
  have hx : CopyExists ω (0,i) := h.1.2.1
  change (reading (copyAt (applyMask ω (mask D)) (0,i)) : ℝ) =
    -(reading (copyAt ω (0,i)) : ℝ)
  rw [copyAt_applyMask (mask_cross (crossClosed_trace he)) hx,
    ite_eq_left (show mask D (0,i) = true by simp [mask,hp]),reading_turn,Int.cast_neg]

theorem preserving_slice (hβ : 0 ≤ β) (hs : MeasurableSet S)
    (hS : ∀ ω p (D : Finset Address), trace ω p = (D : Set Address) →
      (reverse D ω ∈ S ↔ ω ∈ S))
    (i : Index) (D : Finset Address) :
    MeasurePreserving (reverse D) ((networkLaw hβ).toMeasure.restrict (slice S i D))
      ((networkLaw hβ).toMeasure.restrict (slice S i D)) := by
  by_cases hc : CrossClosed D
  · have hp : reverse D ⁻¹' slice S i D = slice S i D := by
      ext ω
      constructor
      · intro h
        exact ⟨⟨(hS ω (0,i) D h.2).mp h.1.1,h.1.2⟩,h.2⟩
      · intro h
        exact ⟨⟨(hS ω (0,i) D h.2).mpr h.1.1,h.1.2⟩,h.2⟩
    have hu : slice S i D ⊆ paired D := fun _ h => paired_trace (p := (0,i)) h.2
    have ht := (preserving_reverse hβ hc).restrict_preimage (measurableSet_slice hs i D)
    rwa [hp,Measure.restrict_restrict_of_subset hu] at ht
  · have hz : slice S i D = ∅ := Set.eq_empty_of_forall_notMem fun _ h =>
      hc (crossClosed_trace (p := (0,i)) h.2)
    exact ⟨measurable_reverse D,by simp [hz]⟩

theorem cancel (hβ : 0 ≤ β) (hs : MeasurableSet S)
    (hS : ∀ ω p (D : Finset Address), trace ω p = (D : Set Address) →
      (reverse D ω ∈ S ↔ ω ∈ S))
    (i : Index) :
    (∫ ω in S ∩ finiteReference i, rootReading (ω,i) ∂(networkLaw hβ).toMeasure) = 0 := by
  refine setIntegral_finiteReference_zero_of_partition (slice S i) (measurableSet_slice hs i)
    (pairwise_slice S i) (union_slice S i) (fun D => ⟨reverse D,preserving_slice hβ hs hS i D,?_⟩)
  exact (ae_restrict_mem (measurableSet_slice hs i D)).mono fun _ h => neg_reading h

end Loop

variable {β : ℝ}

theorem networkLaw_finiteReference_zero (hβ : 0 ≤ β) (i : Index) :
    (∫ ω in finiteReference i, rootReading (ω,i) ∂(networkLaw hβ).toMeasure) = 0 := by
  simpa only [Set.univ_inter] using
    Loop.cancel hβ MeasurableSet.univ (fun _ _ _ _ => Iff.rfl) i

theorem networkLaw_multiple_finiteReference_zero (hβ : 0 ≤ β) (i : Index) :
    (∫ ω in {ω | MultipleInfinite ω} ∩ finiteReference i,
      rootReading (ω,i) ∂(networkLaw hβ).toMeasure) = 0 :=
  Loop.cancel hβ measurableSet_multipleInfinite (fun _ _ _ h => Loop.multiple_reverse h) i

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end
