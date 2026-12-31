module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Tree.Insertion

/-! Only the product of the new roots is visible from the exterior. The statement also covers an empty insertion or an exterior chain surrounding it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Tree

open Finset
open QFTInfra.Foundation (radius)
open scoped Classical

variable {A B : ℝ} {s t : Finset Item} {i j k : Item}

variable {X : Type*} [CommMonoid X] {R : Item → X → X} {v w : Item → X} {x y : X}

variable {C : Item → Prop} {p : Option Item}

def insertAt (A B : ℝ) (s : Finset Item) (C : Item → Prop) (x : X) (p : Option Item) : X :=
  if position A B s C p then x else 1

def plug (A B : ℝ) (s : Finset Item) (C : Item → Prop) (R : Item → X → X) (x : X) :
    Item → X → X := fun i y => R i (y * insertAt A B s C x (some i))

def Encloses (A B : ℝ) (s : Finset Item) (C : Item → Prop) (R : Item → X → X)
    (x y : X) : Prop :=
  ∃ z, Evaluates A B (plug A B s C R x) s z ∧ y = z * insertAt A B s C x none

theorem Encloses.unique {z : X} (h : Encloses A B s C R x y) (h' : Encloses A B s C R x z)
    (hA : 1 ≤ A) (hB : 1 ≤ B) : y = z := by
  obtain ⟨u,hu,rfl⟩ := h
  obtain ⟨v,hv,rfl⟩ := h'
  rw [hu.unique hv hA hB]

theorem Encloses.congr {R' : Item → X → X} (h : Encloses A B s C R x y)
    (he : ∀ i ∈ s, ∀ z, R i z = R' i z) : Encloses A B s C R' x y := by
  obtain ⟨z,hz,rfl⟩ := h
  exact ⟨z,hz.congr (fun i hi _ => he _ hi _),rfl⟩

namespace Insertion

variable (h : Insertion A B s t C)
include h

theorem product_eq (v : Item → X) (hp : Old s p) :
    product A B (s ∪ t) v p = product A B s v p *
      insertAt A B s C (product A B t v none) p := by
  have hd : Disjoint (children A B s p) (children A B t none) :=
    Finset.disjoint_left.mpr fun _ hs ht => Finset.disjoint_left.mp h.separate
      (mem_children.mp hs).1 (mem_children.mp ht).1
  rw [product,h.outside hp]
  by_cases hc : position A B s C p
  · rw [ite_eq_left hc,prod_union hd,insertAt,ite_eq_left hc]
    rfl
  rw [ite_eq_right hc,union_empty,insertAt,ite_eq_right hc,mul_one]
  rfl

theorem graft (hA : 1 ≤ A) (hB : 1 ≤ B) (h₁ : Evaluates A B R (s ∪ t) y)
    (h₂ : Evaluates A B R t x) : Encloses A B s C R x y := by
  obtain ⟨v,hv,rfl⟩ := h₁
  have hi : Solves A B t R v := by
    intro j hj
    rw [hv _ (mem_union_right _ hj),product,h.inside hj]
    rfl
  have he : x = product A B t v none := h₂.unique ⟨v,hi,rfl⟩ hA hB
  subst x
  refine ⟨_,⟨v,?_,rfl⟩,h.product_eq v (fun _ he => nomatch he)⟩
  intro i his
  have hp : Old s (some i) := fun j hj => Option.some.inj hj ▸ his
  rw [hv _ (mem_union_left _ his),h.product_eq v hp]
  rfl

end Insertion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Tree
end
