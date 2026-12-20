module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! Paths after deleting a connected piece, continuity/scalar-phase §4.2.
A path reaching a union has a first hit, so that hit can be reached while
avoiding any piece of the union which does not contain it. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Branch

variable {V : Type*} {G : SimpleGraph V} {A D : Set V} {r u x y z : V}

/-- Reachability in the induced complement, with endpoints in the ambient type. -/
def Avoid (G : SimpleGraph V) (D : Set V) (x y : V) : Prop :=
  ∃ (hx : x ∉ D) (hy : y ∉ D), (G.induce Dᶜ).Reachable ⟨x, hx⟩ ⟨y, hy⟩

theorem Avoid.notMem_right (h : Avoid G D x y) : y ∉ D := by
  obtain ⟨_, hy, _⟩ := h
  exact hy

theorem Avoid.symm (h : Avoid G D x y) : Avoid G D y x := by
  obtain ⟨hx, hy, h⟩ := h
  exact ⟨hy, hx, h.symm⟩

theorem Avoid.trans (h : Avoid G D x y) (h' : Avoid G D y z) : Avoid G D x z := by
  obtain ⟨hx, _, h⟩ := h
  obtain ⟨_, hz, h'⟩ := h'
  exact ⟨hx, hz, h.trans h'⟩

theorem Avoid.reachable (h : Avoid G D x y) : G.Reachable x y := by
  obtain ⟨_, _, h⟩ := h
  exact h.map (SimpleGraph.Embedding.induce Dᶜ).toHom

theorem Avoid.mono (h : Avoid G A x y) (hd : D ⊆ A) : Avoid G D x y := by
  obtain ⟨hx, hy, h⟩ := h
  exact ⟨fun hh => hx (hd hh), fun hh => hy (hd hh),
    h.map (G.induceHomOfLE (Set.compl_subset_compl.mpr hd)).toHom⟩

theorem inside (hc : (G.induce A).Connected) (hd : Disjoint A D)
    (hx : x ∈ A) (hy : y ∈ A) : Avoid G D x y := by
  have h : A ⊆ Dᶜ := fun _ ha hd' => Set.disjoint_left.mp hd ha hd'
  exact ⟨h hx, h hy,
    (hc.preconnected ⟨x, hx⟩ ⟨y, hy⟩).map (G.induceHomOfLE h).toHom⟩

theorem first_hit (h : G.Reachable r x) (hr : r ∉ A) (hx : ¬ Avoid G A r x) :
    ∃ u ∈ A, ∀ D ⊆ A, u ∉ D → Avoid G D r u := by
  suffices h' : Avoid G A r x ∨ (∃ u ∈ A, ∀ D ⊆ A, u ∉ D → Avoid G D r u) from
    h'.resolve_left hx
  clear hx
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact .inl ⟨hr, hr, .rfl⟩
  | @tail y z _ hyz ih =>
    rcases ih with hy | hh
    · have step (D : Set V) (hd : D ⊆ A) (hz : z ∉ D) : Avoid G D r z := by
        obtain ⟨hr', hy', h⟩ := hy.mono hd
        have he : (G.induce Dᶜ).Adj ⟨y, hy'⟩ ⟨z, hz⟩ := hyz
        exact ⟨hr', hz, h.trans he.reachable⟩
      by_cases hz : z ∈ A
      · exact .inr ⟨z, hz, step⟩
      · exact .inl (step A (Set.Subset.refl A) hz)
    · exact .inr hh

private theorem hit_other (hd : Disjoint A D) (ha : (G.induce A).Connected)
    (hu : u ∈ A) (hr : Avoid G D r u) (hx : x ∉ A) (hxd : x ∉ D)
    (h : G.Reachable r x) (hn : ¬ Avoid G D r x) :
    ∃ v ∈ D, Avoid G A x v := by
  obtain ⟨v, hv, he⟩ := first_hit (A := A ∪ D) (h.symm.trans hr.reachable)
    (fun hm => hm.elim hx hxd) (fun h' => h'.notMem_right (Or.inl hu))
  rcases hv with hv | hv
  · have hvd := Set.disjoint_left.mp hd hv
    exact (hn ((hr.trans (inside ha hd hu hv)).trans
      (he D Set.subset_union_right hvd).symm)).elim
  · exact ⟨v, hv, he A Set.subset_union_left (Set.disjoint_left.mp hd.symm hv)⟩

/-- If the root reaches A without crossing D, every two marks separated
from the root by D lie in the same branch after deleting A. -/
theorem same_branch (hd : Disjoint A D) (ha : (G.induce A).Connected)
    (hc : (G.induce D).Connected) (hu : u ∈ A) (hr : Avoid G D r u)
    (hx : x ∉ A) (hy : y ∉ A) (hxd : x ∉ D) (hyd : y ∉ D)
    (h : G.Reachable r x) (h' : G.Reachable r y)
    (hn : ¬ Avoid G D r x) (hn' : ¬ Avoid G D r y) : Avoid G A x y := by
  obtain ⟨v, hv, hv'⟩ := hit_other hd ha hu hr hx hxd h hn
  obtain ⟨w, hw, hw'⟩ := hit_other hd ha hu hr hy hyd h' hn'
  exact (hv'.trans (inside hc hd.symm hv hw)).trans hw'.symm

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Branch
