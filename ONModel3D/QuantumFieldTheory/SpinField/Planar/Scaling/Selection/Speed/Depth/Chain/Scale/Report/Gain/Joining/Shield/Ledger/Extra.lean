module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union

/-! Count newly needed records after a change of
scale. Union and composition can only lower the sum of these
counts because shared records are counted once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Ledger

open Finset
open scoped Classical

variable {U T : Type} [DecidableEq U] {A B C D : Finset U}

def extra (A B : Finset U) : ℕ := (A \ B).card

theorem extra_mono (h : A ⊆ B) (k : C ⊆ D) : extra A D ≤ extra B C := by
  refine card_le_card fun i hi => ?_
  obtain ⟨ha,hd⟩ := mem_sdiff.mp hi
  exact mem_sdiff.mpr ⟨h ha,fun hc => hd (k hc)⟩

theorem extra_union (A B C : Finset U) :
    extra (A ∪ B) C ≤ extra A C + extra B C := by
  refine le_trans (card_le_card ?_) (card_union_le (A \ C) (B \ C))
  intro i hi
  obtain ⟨hab,hc⟩ := mem_sdiff.mp hi
  exact mem_union.mpr ((mem_union.mp hab).imp (fun ha => mem_sdiff.mpr ⟨ha,hc⟩)
    (fun hb => mem_sdiff.mpr ⟨hb,hc⟩))

theorem extra_triangle (A B C : Finset U) : extra A C ≤ extra A B + extra B C := by
  refine le_trans (card_le_card ?_) (card_union_le (A \ B) (B \ C))
  intro i hi
  obtain ⟨ha,hc⟩ := mem_sdiff.mp hi
  by_cases hb : i ∈ B
  · exact mem_union_right _ (mem_sdiff.mpr ⟨hb,hc⟩)
  exact mem_union_left _ (mem_sdiff.mpr ⟨ha,hb⟩)

theorem extra_cover (A B : Finset U) : A.card ≤ extra A B + B.card := by
  refine (card_le_card (show A ⊆ A \ B ∪ B from ?_)).trans (card_union_le _ _)
  rw [sdiff_union_self_eq_union]
  exact subset_union_left

theorem extra_shift (A B C : Finset U) : (A ∪ C).card ≤ extra A B + (B ∪ C).card := by
  refine (extra_cover _ _).trans (Nat.add_le_add_right ?_ _)
  refine card_le_card fun i hi => ?_
  obtain ⟨hac,hn⟩ := mem_sdiff.mp hi
  exact mem_sdiff.mpr ⟨(mem_union.mp hac).resolve_right (fun hc => hn (mem_union_right _ hc)),
    fun hb => hn (mem_union_left _ hb)⟩

theorem extra_list (I : Finset T) (F : T → Finset U) (B : Finset U) :
    extra (I.biUnion F) B ≤ ∑ i ∈ I, extra (F i) B := by
  induction I using Finset.induction_on with
  | empty => simp [extra]
  | @insert i I hi ih =>
    rw [biUnion_insert,sum_insert hi]
    exact (extra_union _ _ _).trans (Nat.add_le_add_left ih _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Ledger
end
