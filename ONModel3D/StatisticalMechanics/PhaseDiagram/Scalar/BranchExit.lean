module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Branch
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
public import ONModel3D.StatisticalMechanics.Translation

/-! Three infinite branches give three distinct boundary witnesses
at every enclosing scale, continuity/scalar-phase §4.2. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar

open QuantumFieldTheory.SpinField.Critical (mem_box_norm)
open Branch

/-- Removing the connected piece leaves three distinct infinite components
in its original component. -/
def Three (G : SimpleGraph Site) (D : Set Site) : Prop :=
  (G.induce D).Connected ∧ ∃ u ∈ D, ∃ b : Fin 3 → ↥(Dᶜ),
    (∀ k, G.Reachable u (b k).val ∧ Set.Infinite {y | Avoid G D (b k).val y}) ∧
    ∀ k l, k ≠ l → ¬ (G.induce Dᶜ).Reachable (b k) (b l)

private theorem enter {V : Type*} {G : SimpleGraph V} {D : Set V} {x y : V}
    (h : G.Reachable x y) (hx : x ∉ D) (hy : y ∈ D) :
    ∃ u v, Avoid G D x u ∧ v ∈ D ∧ G.Adj u v := by
  suffices h' : Avoid G D x y ∨ ∃ u v, Avoid G D x u ∧ v ∈ D ∧ G.Adj u v from
    h'.resolve_left (fun h => h.notMem_right hy)
  clear hy
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact .inl ⟨hx, hx, .rfl⟩
  | @tail u v _ huv ih =>
    rcases ih with hu | hh
    · by_cases hv : v ∈ D
      · exact .inr ⟨u, v, hu, hv, huv⟩
      · have he : (G.induce Dᶜ).Adj ⟨u, hu.notMem_right⟩ ⟨v, hv⟩ := huv
        exact .inl (hu.trans ⟨hu.notMem_right, hv, he.reachable⟩)
    · exact .inr hh

variable {G : SimpleGraph Site} {D : Set Site} {l : ℕ}

private theorem step_box (hstep : ∀ ⦃x y⦄, G.Adj x y → dist x y ≤ 1)
    {x y : Site} (hx : x ∈ box l) (h : G.Adj x y) : y ∈ box (l+1) := by
  rw [mem_box_norm, Nat.cast_add, Nat.cast_one, ← dist_zero_right]
  refine (dist_triangle_right y 0 x).trans ?_
  rw [dist_comm y, dist_zero_left, add_comm]
  exact add_le_add (mem_box_norm.mp hx) (hstep h)

private theorem branch_exit (hstep : ∀ ⦃x y⦄, G.Adj x y → dist x y ≤ 1)
    (hd : D ⊆ (box l : Set Site)) {u x : Site} (hu : u ∈ D) (hx : x ∉ D)
    (h : G.Reachable u x) (hi : Set.Infinite {y | Avoid G D x y}) :
    ∃ z ∈ box (l+1) \ box l, Avoid G D x z := by
  obtain ⟨v, w, hv, hw, hvw⟩ := enter h.symm hx hu
  by_cases hm : v ∈ box l
  · obtain ⟨y, hy, hout⟩ := hi.exists_notMem_finset (box l)
    obtain ⟨hv', hy', hp⟩ := hv.symm.trans hy
    obtain ⟨a, b, ha, hb, hab⟩ := enter (D := {q : ↥(Dᶜ) | q.val ∉ box l})
      hp (fun h => h hm) hout
    have ha' : a.val ∈ box l := of_not_not ha.notMem_right
    exact ⟨b.val, Finset.mem_sdiff.mpr ⟨step_box hstep ha' hab, hb⟩,
      hv.trans ⟨hv', b.property, ha.reachable.trans hab.reachable⟩⟩
  · exact ⟨v, Finset.mem_sdiff.mpr ⟨step_box hstep (hd hw) hvw.symm, hm⟩, hv⟩

theorem Three.boundary (h : Three G D) (hstep : ∀ ⦃x y⦄, G.Adj x y → dist x y ≤ 1)
    (hd : D ⊆ (box l : Set Site)) :
    ∃ u ∈ D, ∃ b : Fin 3 → ↥(Dᶜ),
      (∀ k, (b k).val ∈ box (l+1) \ box l ∧ G.Reachable u (b k).val) ∧
      ∀ k j, k ≠ j → ¬ (G.induce Dᶜ).Reachable (b k) (b j) := by
  obtain ⟨_, u, hu, b, hb, hs⟩ := h
  choose z hz hp using fun k => branch_exit hstep hd hu (b k).property (hb k).1 (hb k).2
  refine ⟨u, hu, fun k => ⟨z k, (hp k).notMem_right⟩,
    fun k => ⟨hz k, (hb k).1.trans (hp k).reachable⟩, ?_⟩
  intro k j hkj h
  obtain ⟨_, _, he⟩ :=
    ((hp k).trans ⟨(hp k).notMem_right, (hp j).notMem_right, h⟩).trans (hp j).symm
  exact hs k j hkj he

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar
