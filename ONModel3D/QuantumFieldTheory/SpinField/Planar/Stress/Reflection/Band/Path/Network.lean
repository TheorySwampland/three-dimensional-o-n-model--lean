module

public import Mathlib.Logic.Relation
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators

/-! Connectivity of an edge configuration and the effect of inserting one edge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Path

open Classical

structure Network (V E : Type) where
  left : E → V
  right : E → V

namespace Network

variable {V E : Type} {g : Network V E} {w : E → Bool} {x y z : V}

def Aligned (g : Network V E) (w : E → Bool) (τ : V → Bool) : Prop :=
  ∀ e, w e = true → τ (g.left e) = τ (g.right e)

/-- Two vertices are linked exactly when all compatible sign assignments
agree there. This representation also allows parallel edges and loops. -/
def Linked (g : Network V E) (w : E → Bool) (x y : V) : Prop :=
  ∀ τ, g.Aligned w τ → τ x = τ y

theorem Linked.refl (g : Network V E) (w : E → Bool) (x : V) : g.Linked w x x :=
  fun _ _ => rfl

theorem Linked.symm (h : g.Linked w x y) : g.Linked w y x :=
  fun τ ht => (h τ ht).symm

theorem Linked.trans (h : g.Linked w x y) (h' : g.Linked w y z) : g.Linked w x z :=
  fun τ ht => (h τ ht).trans (h' τ ht)

theorem Linked.edge (g : Network V E) {e : E} (he : w e = true) :
    g.Linked w (g.left e) (g.right e) := fun _ ht => ht _ he

theorem Linked.preserves (h : g.Linked w x y) (P : V → Prop)
    (hp : ∀ e, w e = true → (P (g.left e) ↔ P (g.right e))) : P x ↔ P y := by
  have ht : g.Aligned w (fun z => decide (P z)) :=
    fun e he => congrArg (fun b : Prop => decide b) (propext (hp e he))
  have hh := h _ ht
  simpa using hh

theorem Linked.left_congr (h : g.Linked w x y) (z : V) :
    g.Linked w x z ↔ g.Linked w y z :=
  ⟨h.symm.trans, h.trans⟩

theorem Linked.right_congr (h : g.Linked w x y) (z : V) :
    g.Linked w z x ↔ g.Linked w z y :=
  ⟨fun h' => h'.trans h, fun h' => h'.trans h.symm⟩

variable [DecidableEq E] {e : E}

/-- Requiring this redundant equality does not change the sign constraints. -/
theorem insert_aligned {τ : V → Bool} :
    g.Aligned (Function.update w e true) τ ↔
      g.Aligned w τ ∧ τ (g.left e) = τ (g.right e) := by
  constructor
  · intro h
    have he := h e (Function.update_self ..)
    refine ⟨fun f hf => ?_, he⟩
    by_cases hfe : f = e
    · exact hfe.symm ▸ he
    exact h _ ((Function.update_of_ne hfe ..).trans hf)
  · rintro ⟨h, he⟩ f hf
    by_cases hfe : f = e
    · exact hfe.symm ▸ he
    exact h _ ((Function.update_of_ne hfe ..).symm.trans hf)

theorem Linked.insert (h : g.Linked w x y) (e : E) :
    g.Linked (Function.update w e true) x y :=
  fun τ ht => h τ (insert_aligned.mp ht).1

theorem inserted (g : Network V E) (w : E → Bool) (e : E) :
    g.Linked (Function.update w e true) (g.left e) (g.right e) :=
  Linked.edge g (Function.update_self ..)

theorem Linked.after_insert (h : g.Linked (Function.update w e true) x z) :
    g.Linked w x z ∨
    (g.Linked w x (g.left e) ∨ g.Linked w x (g.right e)) ∧
    (g.Linked w z (g.left e) ∨ g.Linked w z (g.right e)) := by
  by_cases hx : g.Linked w x z
  · exact .inl hx
  right
  have aux {u v : V} (hu : g.Linked (Function.update w e true) u v) (hn : ¬g.Linked w u v) :
      g.Linked w u (g.left e) ∨ g.Linked w u (g.right e) := by
    by_contra! hnone
    apply hn
    refine (hu.preserves (g.Linked w u) ?_).mp (Linked.refl _ _ _)
    intro f hf
    by_cases he : f = e
    · subst f
      exact iff_of_false hnone.1 hnone.2
    exact (Linked.edge g ((Function.update_of_ne he ..).symm.trans hf)).right_congr u
  exact ⟨aux h hx, aux h.symm (fun h' => hx h'.symm)⟩

end Network

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Path
end
