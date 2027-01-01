module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Part
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Tree.Flat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Surround
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Cut
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! All openings at a given chain use the same exterior context. Shortening the chain and replacing the inner part by a template both preserve that context. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree

open Finset
open scoped Classical

variable {E J ι κ : Type} [CommRing E]

open Network.Flow (Item Family Within Apart Free Legal)
open Network.Flow.Mark.Tree (nodes children mem_children product branch_induction
  Solves Evaluates Encloses Old insertAt plug position nested smaller child_inside)
variable {A B : ℝ} {s : Finset Item} {i j : Item} {X : Type} [CommMonoid X]

open Network.Flow (Sphere innerPart outerPart unmark lowSet highSet lowItem highItem)
open Network.Flow.Mark.Tree (mem_nodes nodes_join injective)
variable {O : Family} {g : Sphere} {k : ℕ} {a : Fin O.1}
    (h : Network.Flow.Room.Cut A B O g k a)

open Network.Flow.Mark.Tree (free_irrefl)
open Network.Flow.Room (Small Fragment)
local notation "C₀" => Network.Flow.Room.Encloses A g
local notation "Ins" => Network.Flow.Mark.Tree.Insertion A B (outer A B O a)

theorem union_opening {t u : Finset Item} {C : Item → Prop}
    (ht : Network.Flow.Mark.Tree.Insertion A B s t C)
    (hu : Network.Flow.Mark.Tree.Insertion A B s u C) :
    Network.Flow.Mark.Tree.Insertion A B s (t ∪ u) C := by
  refine ⟨disjoint_union_right.mpr ⟨ht.separate,hu.separate⟩,?_,?_⟩
  · exact fun i hi j hj => (mem_union.mp hj).elim (ht.outer i hi j) (hu.outer i hi j)
  exact fun i hi j hj => (mem_union.mp hj).elim (ht.inner i hi j) (hu.inner i hi j)

include h

theorem opening_small {t : Finset Item} (ht : ∀ i ∈ t, Small A B g i) :
    Ins t C₀ := by
  refine ⟨disjoint_left.mpr ?_,?_,?_⟩
  · exact fun i hi hj => free_irrefl h.ratio.one h.ratio.large.le i
      ((ht i hj).free (mem_outside h hi).2)
  · exact fun i hi j hj => (ht j hj).outside_not_within (mem_outside h hi).2 h.ratio
  exact fun i hi j hj => (ht j hj).within_iff (mem_outside h hi).2 h.ratio

theorem opening_inner : Ins (inner A B O a) C₀ := by
  refine opening_small h (fun i hi => ?_)
  obtain ⟨hi,hj⟩ := mem_filter.mp hi
  obtain ⟨l,rfl⟩ := mem_nodes.mp hi
  have hl : l ≠ a := fun e => by subst l; exact Network.Flow.Room.within_excludes h.ratio hj hj
  exact ((h.mark.within_iff h.ratio (h.legal hl)).mp hj).smallAt h.ratio

theorem opening_whole : Ins ({O.2 a} ∪ inner A B O a) C₀ := by
  refine union_opening ?_ (opening_inner h)
  refine ⟨disjoint_singleton_right.mpr ?_,?_,?_⟩
  · exact fun hi => (mem_filter.mp hi).2.1 rfl
  · intro i hi j hj
    rw [mem_singleton.mp hj]
    exact (mem_filter.mp hi).2.2
  intro i hi j hj
  rw [mem_singleton.mp hj]
  exact h.mark.encloses_iff h.ratio (mem_outside h hi).1

theorem opening_high (hh : (g,O.2 a) ∈ highSet B) :
    Ins {highItem B h.ratio.base g (O.2 a)} C₀ := by
  refine ⟨disjoint_singleton_right.mpr ?_,?_,?_⟩
  · intro hi
    have hf := (mem_outside h hi).1
    exact free_irrefl h.ratio.one h.ratio.large.le _
      ((Fragment.refl _ _ _).free (h.mark.high h.ratio hh).1 h.ratio.pos.le hf)
  · intro i hi j hj
    rw [mem_singleton.mp hj]
    exact h.mark.outside_high h.ratio hh (mem_outside h hi).1 (mem_outside h hi).2
  intro i hi j hj
  rw [mem_singleton.mp hj,h.mark.high_within_iff h.ratio hh]
  exact h.mark.encloses_iff h.ratio (mem_outside h hi).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree
end
