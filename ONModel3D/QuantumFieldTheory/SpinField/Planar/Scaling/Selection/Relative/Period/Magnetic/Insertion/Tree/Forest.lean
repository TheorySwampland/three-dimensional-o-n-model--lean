module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Seam
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Tree.Flat
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! Every finite containment forest stabilizes after at most one update per item. This constructs the upward states and the exterior observation as actual functions. -/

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

def rank (A B : ℝ) (s : Finset Item) (i : Item) :=
  (s.filter fun j => Within A B j i).card

theorem smaller_rank (hA : 1 ≤ A) (hB : 1 ≤ B) (hj : j ∈ s) (h : Within A B j i) :
    rank A B s j < rank A B s i := by
  refine card_lt_card ⟨?_,?_⟩
  · intro k hk
    obtain ⟨hs,hk⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨hs,nested hA hB hk h⟩
  intro he
  exact lt_irrefl _ (smaller hA hB (mem_filter.mp (he (mem_filter.mpr ⟨hj,h⟩))).2)

variable (R : Item → X → X)

def stage (A B : ℝ) (s : Finset Item) : ℕ → Item → X
  | 0 => fun _ => 1
  | n+1 => fun i => R i (product A B s (stage A B s n) (some i))

theorem stable (hA : 1 ≤ A) (hB : 1 ≤ B) (n : ℕ) (i : Item) (hi : rank A B s i < n) :
    stage R A B s (n+1) i = stage R A B s n i := by
  induction n generalizing i with
  | zero => exact (Nat.not_lt_zero _ hi).elim
  | succ n ih =>
    change R i (product A B s (stage R A B s (n+1)) (some i)) =
      R i (product A B s (stage R A B s n) (some i))
    refine congrArg (R i) (prod_congr rfl fun j hj => ih j ?_)
    exact lt_of_lt_of_le (smaller_rank hA hB (mem_children.mp hj).1 (child_inside hj))
      (Nat.le_of_lt_succ hi)

def states (A B : ℝ) (s : Finset Item) := stage R A B s (s.card+1)

def forest (A B : ℝ) (s : Finset Item) := product A B s (states R A B s) none

theorem solves (hA : 1 ≤ A) (hB : 1 ≤ B) : Solves A B s R (states R A B s) := by
  intro j _
  have hj : rank A B s j < s.card+1 := Nat.lt_succ_of_le (card_filter_le ..)
  exact (stable R hA hB (s.card+1) j hj).symm

theorem evaluates (hA : 1 ≤ A) (hB : 1 ≤ B) :
    Evaluates A B R s (forest R A B s) := ⟨_,solves R hA hB,rfl⟩

def enclose (A B : ℝ) (s : Finset Item) (C : Item → Prop) (x : X) :=
  forest (plug A B s C R x) A B s * insertAt A B s C x none

theorem encloses (hA : 1 ≤ A) (hB : 1 ≤ B) (C : Item → Prop) (x : X) :
    Encloses A B s C R x (enclose R A B s C x) :=
  ⟨_,evaluates _ hA hB,rfl⟩

theorem graft (hA : 1 ≤ A) (hB : 1 ≤ B) {C : Item → Prop} {t : Finset Item}
    (h : Network.Flow.Mark.Tree.Insertion A B s t C) :
    forest R A B (s ∪ t) = enclose R A B s C (forest R A B t) :=
  (h.graft hA hB (evaluates R hA hB) (evaluates R hA hB)).unique
    (encloses R hA hB C _) hA hB

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree
end
