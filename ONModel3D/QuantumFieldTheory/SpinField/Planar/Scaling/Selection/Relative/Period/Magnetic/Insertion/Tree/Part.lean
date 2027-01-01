module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Forest
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Tree.Flat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Surround
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Cut
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! At an arbitrary marked sphere the old branches divide into those below the chain, the chain itself, and the remaining exterior. The two shortened chains are kept precisely when nonempty. -/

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

def inner (A B : ℝ) (O : Family) (a : Fin O.1) :=
  (nodes O).filter fun i => Within A B i (O.2 a)

def outer (A B : ℝ) (O : Family) (a : Fin O.1) :=
  (nodes O).filter fun i => i ≠ O.2 a ∧ ¬ Within A B i (O.2 a)

theorem complete_nodes (A B : ℝ) (O : Family) (a : Fin O.1) :
    nodes O = outer A B O a ∪ ({O.2 a} ∪ inner A B O a) := by
  ext i
  simp only [outer,inner,mem_union,mem_filter,mem_singleton]
  have ha : O.2 a ∈ nodes O := mem_nodes.mpr ⟨a,rfl⟩
  by_cases hi : i = O.2 a
  · subst i
    simp [ha]
  simp [hi]
  tauto

include h

theorem member_outer :
    i ∈ outer A B O a ↔ ∃ b, b ≠ a ∧ ¬ Within A B (O.2 b) (O.2 a) ∧ O.2 b = i := by
  rw [outer,mem_filter,mem_nodes]
  constructor
  · rintro ⟨⟨b,rfl⟩,hn,hw⟩
    exact ⟨b,fun he => hn (congrArg _ he),hw,rfl⟩
  rintro ⟨b,hb,hc,rfl⟩
  exact ⟨⟨b,rfl⟩,(injective h.ratio.one h.ratio.large.le h.legal).ne hb,hc⟩

theorem mem_outside (hi : i ∈ outer A B O a) :
    Free A B i (O.2 a) ∧ Network.Flow.Room.Outside A B g i := by
  obtain ⟨b,hb,hc,rfl⟩ := (member_outer h).mp hi
  exact ⟨h.legal hb,(h.mark.outside_iff h.ratio (h.legal hb)).mp hc⟩

theorem nodes_inner :
    nodes (innerPart B g O) = inner A B O a ∪
      (if (g,O.2 a) ∈ lowSet then {lowItem B g (O.2 a)} else ∅) := by
  ext i
  have he : i ∈ inner A B O a ↔ ∃ b, Within A B (O.2 b) (O.2 a) ∧ O.2 b = i := by
    rw [inner,mem_filter,mem_nodes]
    constructor
    · rintro ⟨⟨b,rfl⟩,hb⟩
      exact ⟨_,hb,rfl⟩
    rintro ⟨b,hb,rfl⟩
    exact ⟨⟨b,rfl⟩,hb⟩
  rw [mem_nodes,h.iff_left,mem_union,he]
  by_cases hw : (g,O.2 a) ∈ lowSet <;> simp [hw,eq_comm]

theorem nodes_outer :
    nodes (outerPart B h.ratio.base g O) = outer A B O a ∪
      (if (g,O.2 a) ∈ highSet B then {highItem B h.ratio.base g (O.2 a)} else ∅) := by
  ext i
  rw [mem_nodes,h.iff_right,mem_union,member_outer h]
  by_cases hw : (g,O.2 a) ∈ highSet B <;> simp [hw,eq_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree
end
