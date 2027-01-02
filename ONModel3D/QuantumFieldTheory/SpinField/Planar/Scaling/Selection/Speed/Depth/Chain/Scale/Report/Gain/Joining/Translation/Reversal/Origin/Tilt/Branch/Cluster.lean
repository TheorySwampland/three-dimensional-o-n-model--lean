module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Tilt.Branch.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.Attach

/-! The part reached from a root set is the maximal attached subset. Its free boundary is precisely the set of additional sites that could be reached in one move. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Switch.Branch

open Finset
open Shield.Frontier.Letter (Attached)
open scoped Classical

variable {N : Site → Finset Site} {L A S U : Finset Site} {i : Site}

def groups (N : Site → Finset Site) (L S : Finset Site) :=
  S.powerset.filter (Attached N L)

def core (N : Site → Finset Site) (L S : Finset Site) :=
  (groups N L S).biUnion id

def rim (N : Site → Finset Site) (L A : Finset Site) :=
  (L ∪ A.biUnion N) \ A

theorem mem_groups : A ∈ groups N L S ↔ A ⊆ S ∧ Attached N L A := by
  simp only [groups,mem_filter,mem_powerset]

theorem into_core (h : A ⊆ S) (ha : Attached N L A) : A ⊆ core N L S :=
  fun _ hi => mem_biUnion.mpr ⟨A,mem_groups.mpr ⟨h,ha⟩,hi⟩

theorem core_subset (N : Site → Finset Site) (L S : Finset Site) : core N L S ⊆ S := by
  intro x hx
  obtain ⟨A,hA,hi⟩ := mem_biUnion.mp hx
  exact (mem_groups.mp hA).1 hi

theorem attach_inter (ha : Attached N L A) (hs : A ⊆ S)
    (hu : (U ∩ A).Nonempty) :
    ∃ x ∈ U, x ∈ L ∨ ∃ y ∈ S, y ∉ U ∧ x ∈ N y := by
  obtain ⟨x,hx,h⟩ := ha _ inter_subset_right hu
  refine ⟨x,(mem_inter.mp hx).1,h.imp id ?_⟩
  rintro ⟨y,hy,ht,he⟩
  exact ⟨y,hs hy,fun h => ht (mem_inter.mpr ⟨h,hy⟩),he⟩

theorem core_attached (N : Site → Finset Site) (L S : Finset Site) :
    Attached N L (core N L S) := by
  rintro U hu ⟨i,hi⟩
  obtain ⟨A,hA,ha⟩ := mem_biUnion.mp (hu hi)
  obtain ⟨hs,h⟩ := mem_groups.mp hA
  exact attach_inter h (into_core hs h) ⟨i,mem_inter.mpr ⟨hi,ha⟩⟩

theorem attach_site (ha : Attached N L A) (hi : i ∈ rim N L A) :
    Attached N L (insert i A) := by
  intro U hu hn
  by_cases hh : (U ∩ A).Nonempty
  · exact attach_inter ha (subset_insert ..) hh
  obtain ⟨x,hx⟩ := hn
  have he : x = i := (mem_insert.mp (hu hx)).resolve_right fun h =>
    hh ⟨x,mem_inter.mpr ⟨hx,h⟩⟩
  subst x
  refine ⟨i,hx,?_⟩
  rcases mem_union.mp (mem_sdiff.mp hi).1 with h|h
  · exact Or.inl h
  obtain ⟨y,hy,h⟩ := mem_biUnion.mp h
  exact Or.inr ⟨y,mem_insert_of_mem hy,fun h' => hh ⟨y,mem_inter.mpr ⟨h',hy⟩⟩,h⟩

theorem core_closed (N : Site → Finset Site) (L S : Finset Site) :
    Disjoint S (rim N L (core N L S)) := by
  refine disjoint_left.mpr fun i hi hj => ?_
  exact (mem_sdiff.mp hj).2
    (into_core (insert_subset hi (core_subset N L S))
      (attach_site (core_attached N L S) hj) (mem_insert_self _ _))

theorem core_unique (ha : Attached N L A) (hs : A ⊆ S) (hd : Disjoint S (rim N L A)) :
    core N L S = A := by
  refine Subset.antisymm ?_ (into_core hs ha)
  intro i hi
  by_contra h
  obtain ⟨x,hx,hx'⟩ := core_attached N L S _ sdiff_subset ⟨i,mem_sdiff.mpr ⟨hi,h⟩⟩
  obtain ⟨hu,hv⟩ := mem_sdiff.mp hx
  refine disjoint_left.mp hd (core_subset N L S hu) (mem_sdiff.mpr ⟨?_,hv⟩)
  rcases hx' with he|⟨y,hy,hy',he⟩
  · exact mem_union_left _ he
  have hya : y ∈ A := by
    by_contra hn
    exact hy' (mem_sdiff.mpr ⟨hy,hn⟩)
  exact mem_union_right _ (mem_biUnion.mpr ⟨y,hya,he⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Switch.Branch
end
