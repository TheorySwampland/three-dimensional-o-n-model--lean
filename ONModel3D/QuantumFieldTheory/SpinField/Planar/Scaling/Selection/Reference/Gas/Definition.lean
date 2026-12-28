module

public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset

/-! The finite hard-core sum before a change of scale. Objects can
represent connected supports of arbitrary size. Exclusion is reflexive
so an object cannot occur twice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference

open Finset
open scoped Classical

structure Gas (I : Type*) where
  clash : I → I → Prop
  self : ∀ i, clash i i
  symm : ∀ {i j}, clash i j → clash j i

namespace Gas

variable {I : Type*} (G : Gas I) {s t b : Finset I} {i : I}

def Allowed (s : Finset I) : Prop := ∀ i ∈ s, ∀ j ∈ s, G.clash i j → i = j

def Apart (s t : Finset I) : Prop := ∀ i ∈ s, ∀ j ∈ t, ¬G.clash i j

def avoid (s b : Finset I) := s.filter fun i => ∀ j ∈ b, ¬G.clash i j

def families (s : Finset I) := s.powerset.filter G.Allowed

def partition {A : Type*} [CommSemiring A] (a : I → A) (s : Finset I) : A :=
  ∑ t ∈ G.families s, ∏ i ∈ t, a i

theorem avoid_subset (s b : Finset I) : G.avoid s b ⊆ s := filter_subset _ _

theorem avoid_iff : t ⊆ G.avoid s b ↔ t ⊆ s ∧ G.Apart t b := by
  constructor
  · exact fun h => ⟨h.trans (G.avoid_subset _ _),fun _ hi => (mem_filter.mp (h hi)).2⟩
  · exact fun h i hi => mem_filter.mpr ⟨h.1 hi,h.2 i hi⟩

theorem mem_families : t ∈ G.families s ↔ t ⊆ s ∧ G.Allowed t := by
  simp only [families, mem_filter, mem_powerset]

theorem empty {A : Type*} [CommSemiring A] (a : I → A) : G.partition a ∅ = 1 := by
  have he : G.Allowed ∅ := by simp [Allowed]
  simp [partition, families, filter_singleton, he]

variable {G}

theorem Apart.flip (h : G.Apart s t) : G.Apart t s :=
  fun _ hi _ hj he => h _ hj _ hi (G.symm he)

theorem Apart.disjoint (h : G.Apart s t) : Disjoint s t :=
  disjoint_left.mpr fun i hi hj => h _ hi _ hj (G.self i)

theorem Allowed.mono (h : G.Allowed s) (hs : t ⊆ s) : G.Allowed t :=
  fun _ hi _ hj => h _ (hs hi) _ (hs hj)

theorem Allowed.union (h : G.Allowed s) (ht : G.Allowed t) (he : G.Apart s t) :
    G.Allowed (s ∪ t) := by
  intro i hi j hj hc
  rcases mem_union.mp hi with hi | hi <;> rcases mem_union.mp hj with hj | hj
  · exact h _ hi _ hj hc
  · exact (he _ hi _ hj hc).elim
  · exact (he.flip _ hi _ hj hc).elim
  · exact ht _ hi _ hj hc

variable (G)

private theorem avoiding (hi : i ∉ s) :
    G.families (G.avoid s {i}) = s.powerset.filter (fun t => G.Allowed (insert i t)) := by
  ext t
  rw [G.mem_families, G.avoid_iff, mem_filter, mem_powerset]
  constructor
  · rintro ⟨⟨ht,ha⟩,hb⟩
    have hs : G.Allowed {i} := by
      intro x hx y hy _
      exact (mem_singleton.mp hx).trans (mem_singleton.mp hy).symm
    exact ⟨ht, by simpa using hs.union hb ha.flip⟩
  · rintro ⟨ht,h⟩
    refine ⟨⟨ht,?_⟩,h.mono (subset_insert _ _)⟩
    intro j hj k hk hc
    rw [mem_singleton] at hk
    subst k
    have hji := h j (mem_insert_of_mem hj) i (mem_insert_self _ _) hc
    exact hi (hji ▸ ht hj)

/-- Delete one object, or occupy it and remove its full exclusion
neighborhood. -/
theorem insert_eq {A : Type*} [CommSemiring A] (a : I → A) (hi : i ∉ s) :
    G.partition a (insert i s) = G.partition a s + a i * G.partition a (G.avoid s {i}) := by
  rw [partition, families, sum_filter, sum_powerset_insert hi, partition, families, sum_filter,
    partition, G.avoiding hi, sum_filter, mul_sum]
  apply congrArg (_ + ·)
  refine sum_congr rfl fun t ht => ?_
  rw [prod_insert (notMem_mono (mem_powerset.mp ht) hi), mul_ite, mul_zero]

end Gas
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference
