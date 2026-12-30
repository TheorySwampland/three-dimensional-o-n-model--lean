module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Pairwise.Basic
import Mathlib.Tactic.Linarith

/-! Count ancestors at a moving frontier. A replacement
pays once for each new branch. Having at least two children permits
charging the whole list to its surviving members. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier

open Finset
open scoped Classical

structure Layout (T : Type) where
  level : T → ℕ
  pivot : ℕ
  last : ℕ
  apart : T → T → Prop
  no_self : ∀ e, ¬ apart e e
  symmetric : ∀ {e i}, apart e i → apart i e
  nodes : ℕ → Finset T → ℕ
  depth : ∀ {b I}, ∀ e ∈ I, level e ≤ b + nodes b I
  width : ℕ

/-- The initial level is no finer than the level at which
the change of law takes effect. -/
structure Batch {T : Type} (L : Layout T) (b : ℕ) (I : Finset T) : Prop where
  above : b ≤ L.pivot
  later : ∀ e ∈ I, b ≤ L.level e
  split : (I : Set T).Pairwise L.apart
  count : L.nodes b I ≤ 2 * L.width * I.card

/-- The child boxes fit in their parent. Their ancestor charge
is computed only over the levels missing from the parent's list. -/
structure Children {T : Type} (L : Layout T) (e : T) (S : Finset T) : Prop where
  many : 2 ≤ S.card
  later : ∀ i ∈ S, L.level e < L.level i
  split : (S : Set T).Pairwise L.apart
  keep : ∀ i ∈ S, ∀ j, L.apart e j → L.apart i j
  base : L.nodes (L.level e) S ≤ L.width * S.card
  extra : ∀ {b I}, Batch L b (insert e I) → e ∉ I →
    L.nodes b (S ∪ I) ≤ L.nodes b (insert e I) + L.width * S.card

variable {T : Type} {L : Layout T} {I S : Finset T} {e : T} {b : ℕ}

theorem Children.first (h : Children L e S) (he : L.level e ≤ L.pivot) :
    Batch L (L.level e) S := by
  exact ⟨he,fun i hi => (h.later i hi).le,h.split,
    h.base.trans (Nat.mul_le_mul_right _ (by omega))⟩

theorem Batch.rest (h : Batch L b (insert e I)) (he : e ∉ I) :
    (I : Set T).Pairwise L.apart ∧ ∀ j ∈ I, L.apart e j := by
  have hs := h.split
  rw [coe_insert, Set.pairwise_insert_of_notMem (show e ∉ (I : Set T) from he)] at hs
  exact ⟨hs.1,fun j hj => (hs.2 j hj).1⟩

theorem Batch.replace (h : Batch L b (insert e I)) (he : e ∉ I)
    (hs : Children L e S) : Disjoint S I ∧ Batch L b (S ∪ I) := by
  obtain ⟨hp,hq⟩ := h.rest he
  have hd : Disjoint S I :=
    disjoint_left.mpr fun i hi hj => L.no_self i (hs.keep i hi i (hq i hj))
  refine ⟨hd,h.above,?_,?_,?_⟩
  · intro i hi
    rcases mem_union.mp hi with hi|hi
    · exact (h.later _ (mem_insert_self _ _)).trans (hs.later i hi).le
    exact h.later _ (mem_insert_of_mem hi)
  · rw [coe_union,Set.pairwise_union]
    refine ⟨hs.split,hp,fun i hi j hj _ => ?_⟩
    have hx := hs.keep i hi j (hq j hj)
    exact ⟨hx,L.symmetric hx⟩
  · refine (hs.extra h he).trans ((Nat.add_le_add_right h.count _).trans ?_)
    rw [card_union_of_disjoint hd,card_insert_of_notMem he]
    have hm := Nat.mul_le_mul_left L.width hs.many
    linarith only [hm]

theorem Batch.length (h : Batch L b I) (he : e ∈ I) (ht : L.last < L.level e) :
    L.last < L.pivot + 2 * L.width * I.card :=
  ht.trans_le ((L.depth e he).trans (Nat.add_le_add h.above h.count))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier
end
