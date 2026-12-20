module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.BlueLoopMask
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.LabelStepFlip
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.PalmNetworkCancellation

/-! A reference copy determines an undirected trace consisting of both
half-edges of every copy in its orbit. The trace is determined by the
partner maps alone and is unchanged when the first directions turn.
There is no requirement that the trace visit each site only once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

open Filter MeasureTheory
open scoped Topology ENNReal

namespace Loop

variable {ω : Network} {p q : Address} {D : Finset Address}

def trace (ω : Network) (p : Address) : Set Address :=
  {q | (stepPerm ω).SameCycle p q ∨ (stepPerm ω).SameCycle p (cross q)}

theorem self_mem_trace (ω : Network) (p : Address) : p ∈ trace ω p :=
  Or.inl Equiv.Perm.SameCycle.rfl

theorem trace_cross (ω : Network) (p q : Address) :
    cross q ∈ trace ω p ↔ q ∈ trace ω p := by
  simp only [trace,Set.mem_ofPred_eq,cross_involutive q,or_comm]

theorem trace_zpow (ω : Network) (p q : Address) (n : ℤ) :
    (stepPerm ω ^ n) q ∈ trace ω p ↔ q ∈ trace ω p := by
  have he : cross ((stepPerm ω ^ n) q) = (stepPerm ω ^ (-n)) (cross q) := by
    rw [stepPerm_zpow_cross,neg_neg]
  simp only [trace,Set.mem_ofPred_eq,he,Equiv.Perm.sameCycle_zpow_right]

theorem trace_partner (ω : Network) (p q : Address) :
    pairAddress ω.2 q ∈ trace ω p ↔ q ∈ trace ω p := by
  have h := (trace_zpow ω p (cross q) 1).trans (trace_cross ω p q)
  rw [zpow_one] at h
  change pairAddress ω.2 (cross (cross q)) ∈ trace ω p ↔ _ at h
  rwa [cross_involutive q] at h

theorem measurableSet_trace_mem (p q : Address) : MeasurableSet {ω | q ∈ trace ω p} :=
  (measurableSet_sameCycle p q).union (measurableSet_sameCycle p (cross q))

theorem measurableSet_trace (p : Address) (D : Finset Address) :
    MeasurableSet {ω | trace ω p = (D : Set Address)} := by
  simp only [Set.ext_iff,Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro q
  by_cases h : q ∈ (D : Set Address)
  · simpa only [h,iff_true] using measurableSet_trace_mem p q
  · simp only [h,iff_false]
    exact (measurableSet_trace_mem p q).compl

theorem trace_finite_iff (ω : Network) (p : Address) :
    (trace ω p).Finite ↔ ¬Function.Injective (fun n : ℤ => (stepPerm ω ^ n) p) := by
  constructor
  · intro hf hi
    exact Set.infinite_range_of_injective hi (hf.subset (fun _ h => Or.inl h))
  · intro hn
    have hs := finite_range_of_not_injective (stepPerm ω) p hn
    exact hs.union (hs.preimage cross_involutive.injective.injOn)

theorem mem_finiteReference_trace (ω : Network) (i : Index) :
    ω ∈ finiteReference i ↔ ω ∈ reference i ∧ (trace ω (0,i)).Finite := by
  rw [mem_finiteReference,trace_finite_iff]
  refine and_congr_right fun hr => not_congr ?_
  have hd := (departure_isAt_iff ω (0,i)).mpr ((mem_reference_iff ω (0,i)).mpr hr)
  rw [InfiniteOrbit,and_iff_right hd,departure]
  split
  · exact Iff.rfl
  · exact injective_zpow_cross _ _

theorem crossClosed_trace (he : trace ω p = (D : Set Address)) : CrossClosed D := by
  intro r
  have h := trace_cross ω p r
  rw [he] at h
  exact h

theorem paired_trace (he : trace ω p = (D : Set Address)) : ω ∈ paired D := by
  intro x _ j
  have h := trace_partner ω p (x,indexOf j)
  rw [he,pairAddress,pairIndex_indexOf] at h
  change (x,indexOf ((ω.2 x).2.val j)) ∈ D ↔ (x,indexOf j) ∈ D at h
  simp only [mask,h]

theorem infinite_not_mem_trace (he : trace ω p = (D : Set Address))
    (hi : InfiniteOrbit ω q) : q ∉ D := by
  intro hq
  apply Set.infinite_range_of_injective hi.2
  refine D.finite_toSet.subset ?_
  rintro _ ⟨n,rfl⟩
  have h := trace_zpow ω p q n
  rw [he] at h
  exact h.mpr hq

end Loop

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end
