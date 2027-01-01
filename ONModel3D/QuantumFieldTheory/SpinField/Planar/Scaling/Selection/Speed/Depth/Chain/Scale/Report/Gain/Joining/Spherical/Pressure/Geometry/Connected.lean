module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion.Record

/-! A connected union of connected supports has no separated
nonempty split. This criterion also handles overlapping supports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry


open Reference Finset Translation.Vacuum
open scoped Classical

variable {I J X : Type} {G : Gas I} {H : Gas X} {S : Finset I}
    {U : I → Finset X} {s t u : Finset X}

theorem side (hs : H.Connected s) (hh : s ⊆ t ∪ u) (ha : H.Apart t u)
    (hx : ∃ x ∈ s, x ∈ t) : s ⊆ t := by
  obtain ⟨x,hx,ht⟩ := hx
  intro y hy
  by_contra hn
  have he : s = s ∩ t ∪ s ∩ u := by
    rw [← inter_union_distrib_left,inter_eq_left.mpr hh]
  exact hs.2 _ _ ⟨x,mem_inter.mpr ⟨hx,ht⟩⟩
    ⟨y,mem_inter.mpr ⟨hy,(mem_union.mp (hh hy)).resolve_left hn⟩⟩
    he (ha.restrict inter_subset_right inter_subset_right)

theorem connected (h : G.Connected S) (hh : ∀ i ∈ S, H.Connected (U i))
    (hc : ∀ i ∈ S, ∀ j ∈ S, G.clash i j → ¬ H.Apart (U i) (U j)) :
    H.Connected (S.biUnion U) := by
  refine ⟨?_,?_⟩
  · obtain ⟨i,hi⟩ := h.1
    obtain ⟨x,hx⟩ := (hh i hi).1
    exact ⟨x,mem_biUnion.mpr ⟨i,hi,hx⟩⟩
  intro t u ht hu he ha
  let P (v : Finset X) := S.filter fun i => U i ⊆ v
  have hn (v w : Finset X) (hv : v.Nonempty)
      (hp : S.biUnion U = v ∪ w) (hd : H.Apart v w) : (P v).Nonempty := by
    obtain ⟨x,hx⟩ := hv
    obtain ⟨i,hi,hx'⟩ := mem_biUnion.mp (show x ∈ S.biUnion U by
      rw [hp]; exact mem_union_left _ hx)
    have hm := (subset_biUnion_of_mem U hi).trans hp.subset
    exact ⟨i,mem_filter.mpr ⟨hi,side (hh i hi) hm hd ⟨x,hx',hx⟩⟩⟩
  have hm : S = P t ∪ P u := by
    refine Subset.antisymm ?_ (union_subset (filter_subset _ _) (filter_subset _ _))
    intro i hi
    have hx := (subset_biUnion_of_mem U hi).trans he.subset
    obtain ⟨x,hx'⟩ := (hh i hi).1
    rcases mem_union.mp (hx hx') with ht'|hu'
    · exact mem_union_left _ (mem_filter.mpr
        ⟨hi,side (hh i hi) hx ha ⟨x,hx',ht'⟩⟩)
    rw [union_comm t u] at hx
    exact mem_union_right _ (mem_filter.mpr
      ⟨hi,side (hh i hi) hx ha.flip ⟨x,hx',hu'⟩⟩)
  refine h.2 _ _ (hn t u ht he ha) (hn u t hu (he.trans (union_comm _ _)) ha.flip) hm ?_
  intro i hi j hj hij
  obtain ⟨hi,hu⟩ := mem_filter.mp hi
  obtain ⟨hj,hv⟩ := mem_filter.mp hj
  exact hc i hi j hj hij (ha.restrict hu hv)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry
end
