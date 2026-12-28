module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Path.Network

/-! Deleting an edge incident to the active source in a prescribed list of disjoint connections. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Path

open Classical

namespace Network

variable {V E : Type} {g : Network V E} {w : E → Bool} {x y z : V} {p : List (V × V)}

def Pairs (g : Network V E) (w : E → Bool) : List (V × V) → Prop
  | [] => True
  | (x, y) :: l => g.Linked w x y ∧ (∀ a ∈ l, ¬ g.Linked w x a.1) ∧ g.Pairs w l

theorem pairs_cons :
    g.Pairs w ((x, y) :: p) ↔
      g.Linked w x y ∧ (∀ a ∈ p, ¬ g.Linked w x a.1) ∧ g.Pairs w p := Iff.rfl

theorem pairs_one : g.Pairs w [(x, y)] ↔ g.Linked w x y := by
  simp [Pairs]

theorem Linked.head (h : g.Linked w x y) :
    g.Pairs w ((x, z) :: p) ↔ g.Pairs w ((y, z) :: p) := by
  simp only [pairs_cons, h.left_congr]

/-- Specify either orientation of the selected edge. -/
def Ends (g : Network V E) (e : E) (x y : V) : Prop :=
  (g.left e = x ∧ g.right e = y) ∨ (g.left e = y ∧ g.right e = x)

theorem Ends.symm {e : E} (he : g.Ends e x y) : g.Ends e y x := Or.symm he

variable [DecidableEq E] {e : E}

theorem Ends.inserted (he : g.Ends e x y) (w : E → Bool) :
    g.Linked (Function.update w e true) x y := by
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact g.inserted _ e
  · exact (g.inserted _ e).symm

theorem Ends.start_link (he : g.Ends e x y)
    (h : g.Linked (Function.update w e true) x z) :
    g.Linked w x z ∨ g.Linked w y z := by
  rcases h.after_insert with h' | ⟨_, h'⟩
  · exact Or.inl h'
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h'.imp Linked.symm Linked.symm
  · exact h'.symm.imp Linked.symm Linked.symm

theorem Ends.far_link (he : g.Ends e x y) {u v : V}
    (h : g.Linked (Function.update w e true) u v)
    (hne : ¬ g.Linked (Function.update w e true) x u) :
    g.Linked w u v := by
  rcases h.after_insert with h' | ⟨h', _⟩
  · exact h'
  exfalso
  apply hne
  have hi := he.inserted w
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h'.elim (fun h => h.symm.insert e) (fun h => hi.trans (h.symm.insert e))
  · exact h'.elim (fun h => hi.trans (h.symm.insert e)) (fun h => h.symm.insert e)

theorem Ends.far_pairs (he : g.Ends e x y)
    (h : g.Pairs (Function.update w e true) p)
    (hne : ∀ a ∈ p, ¬ g.Linked (Function.update w e true) x a.1) :
    g.Pairs w p := by
  induction p with
  | nil => trivial
  | cons a l ih =>
    rcases a with ⟨u, v⟩
    obtain ⟨hu, hv, hl⟩ := pairs_cons.mp h
    exact pairs_cons.mpr ⟨he.far_link hu (hne _ List.mem_cons_self),
      fun b hb hh => hv b hb (hh.insert e),
      ih hl (fun b hb => hne b (List.mem_cons_of_mem _ hb))⟩

theorem Ends.delete (he : g.Ends e x y)
    (h : g.Pairs (Function.update w e true) ((x, z) :: p)) :
    g.Pairs w ((x, z) :: p) ∨ g.Pairs w ((y, z) :: p) := by
  obtain ⟨hu, hv, hl⟩ := pairs_cons.mp h
  have hp := he.far_pairs hl hv
  exact (he.start_link hu).imp
    (fun h' => pairs_cons.mpr ⟨h', fun b hb hh => hv b hb (hh.insert e), hp⟩)
    (fun h' => pairs_cons.mpr ⟨h', fun b hb hh =>
      hv b hb ((he.inserted w).trans (hh.insert e)), hp⟩)

theorem Ends.single (he : g.Ends e x y) :
    g.Pairs (Function.update w e true) [(x, z)] ↔
      g.Pairs w [(x, z)] ∨ g.Pairs w [(y, z)] := by
  refine ⟨he.delete, ?_⟩
  simp only [pairs_one]
  exact Or.rec (fun h => h.insert e) (fun h => (he.inserted w).trans (h.insert e))

theorem redundant (h : g.Linked w (g.left e) (g.right e)) :
    g.Pairs (Function.update w e true) p ↔ g.Pairs w p := by
  have ha : g.Aligned (Function.update w e true) = g.Aligned w := by
    ext τ
    rw [insert_aligned]
    exact and_iff_left_of_imp (h τ)
  have he : g.Linked (Function.update w e true) = g.Linked w := by
    unfold Linked
    rw [ha]
  induction p with
  | nil => exact Iff.rfl
  | cons a l ih =>
    rcases a with ⟨u, v⟩
    simp only [pairs_cons, he, ih]

end Network

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Path
end
