module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Tree.Solution

/-! Insert a finite forest into a common opening. All its roots acquire the same new parent, possibly the absent parent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Tree

open Finset
open QFTInfra.Foundation (radius)
open scoped Classical

variable {A B : ℝ} {s t : Finset Item} {i j k : Item}

variable {C : Item → Prop} {p : Option Item}

/-- No old item lies in a newly inserted item. Which old items
surround the insertion is independent of the new item examined. -/
structure Insertion (A B : ℝ) (s t : Finset Item) (C : Item → Prop) : Prop where
  separate : Disjoint s t
  outer : ∀ i ∈ s, ∀ j ∈ t, ¬ Within A B i j
  inner : ∀ i ∈ s, ∀ j ∈ t, Within A B j i ↔ C i

def position (A B : ℝ) (s : Finset Item) (C : Item → Prop) : Option Item → Prop
  | none => ∀ i ∈ s, ¬ C i
  | some i => i ∈ s ∧ C i ∧ ∀ k ∈ s, C k → ¬ Within A B k i

def Old (s : Finset Item) (p : Option Item) : Prop := ∀ i, p = some i → i ∈ s

namespace Insertion

variable (h : Insertion A B s t C)
include h

theorem inside (hj : j ∈ t) : children A B (s ∪ t) (some j) = children A B t (some j) := by
  ext i
  rw [mem_children,mem_children]
  constructor
  · intro hi
    refine ⟨(mem_union.mp hi.1).resolve_left (fun his => h.outer i his j hj hi.2.2.1),
      hj,hi.2.2.1,fun k hk => hi.2.2.2 k (mem_union_right _ hk)⟩
  intro hi
  refine ⟨mem_union_right _ hi.1,mem_union_right _ hj,hi.2.2.1,fun k hk hik hkj => ?_⟩
  rcases mem_union.mp hk with hk|hk
  · exact h.outer k hk j hj hkj
  exact hi.2.2.2 k hk hik hkj

theorem outer_parent (hp : Old s p) (hj : j ∈ s) :
    parent A B (s ∪ t) p j ↔ parent A B s p j := by
  cases p with
  | none =>
    constructor
    · exact fun he i hi => he i (mem_union_left _ hi)
    intro he i hi
    exact (mem_union.mp hi).elim (he i) (h.outer j hj i)
  | some i =>
    constructor
    · exact fun he => ⟨hp i rfl,he.2.1,fun k hk => he.2.2 k (mem_union_left _ hk)⟩
    intro he
    refine ⟨mem_union_left _ he.1,he.2.1,fun k hk hjk => ?_⟩
    exact he.2.2 k ((mem_union.mp hk).resolve_right (fun hkt => h.outer j hj k hkt hjk)) hjk

theorem inner_parent (hp : Old s p) (hj : j ∈ t) :
    parent A B (s ∪ t) p j ↔ parent A B t none j ∧ position A B s C p := by
  cases p with
  | none =>
    constructor
    · intro he
      exact ⟨fun i hi => he i (mem_union_right _ hi),
        fun i hi hc => he i (mem_union_left _ hi) ((h.inner i hi j hj).mpr hc)⟩
    rintro ⟨h₁,h₂⟩ i hi hji
    rcases mem_union.mp hi with hi|hi
    · exact h₂ i hi ((h.inner i hi j hj).mp hji)
    exact h₁ i hi hji
  | some i =>
    have hi := hp i rfl
    constructor
    · intro he
      have hc := (h.inner i hi j hj).mp he.2.1
      exact ⟨fun k hk hjk => he.2.2 k (mem_union_right _ hk) hjk ((h.inner i hi k hk).mpr hc),
        hi,hc,fun k hk hck => he.2.2 k (mem_union_left _ hk) ((h.inner k hk j hj).mpr hck)⟩
    rintro ⟨h₁,h₂⟩
    refine ⟨mem_union_left _ hi,(h.inner i hi j hj).mpr h₂.2.1,fun k hk hjk => ?_⟩
    rcases mem_union.mp hk with hk|hk
    · exact h₂.2.2 k hk ((h.inner k hk j hj).mp hjk)
    exact (h₁ k hk hjk).elim

theorem outside (hp : Old s p) :
    children A B (s ∪ t) p = children A B s p ∪
      if position A B s C p then children A B t none else ∅ := by
  ext j
  have he : j ∈ (if position A B s C p then children A B t none else ∅) ↔
      position A B s C p ∧ j ∈ t ∧ parent A B t none j := by
    by_cases hc : position A B s C p <;> simp [hc,mem_children]
  rw [mem_children,mem_union,mem_union,mem_children,he]
  constructor
  · rintro ⟨hj|hj,hj'⟩
    · exact Or.inl ⟨hj,(h.outer_parent hp hj).mp hj'⟩
    obtain ⟨hr,hc⟩ := (h.inner_parent hp hj).mp hj'
    exact Or.inr ⟨hc,hj,hr⟩
  rintro (⟨hj,hj'⟩|⟨hc,hj,hj'⟩)
  · exact ⟨Or.inl hj,(h.outer_parent hp hj).mpr hj'⟩
  exact ⟨Or.inr hj,(h.inner_parent hp hj).mpr ⟨hj',hc⟩⟩

end Insertion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Tree
end
