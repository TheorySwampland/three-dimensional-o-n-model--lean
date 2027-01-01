module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Relocate
import Mathlib.Tactic.Linarith

/-! Changing the center of a single magnetic input preserves validity and the full containment order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized

open Network Network.Flow Network.Flow.Mark
open Speed.Depth.Radial.Magnetic.Word
open Critical (Spacing)
open QFTInfra.Foundation (Point radius)
open Filter Finset
open scoped Topology Classical

variable {A B : ℝ} {w : Family} {t u : Leg}

def changeLeg (t u : Leg) (i : Item) : Item := if i = .inl t then .inl u else i

theorem into_point (ha : 1 ≤ A) (hb : 1 ≤ B) (i : Item) :
    ¬Within A B i (.inl u) := by
  have h₁ : 0 ≤ radius (i.center - u.1) := Real.sqrt_nonneg _
  have h₂ := mul_pos (zero_lt_one.trans_le ha) (Item.last_pos hb i)
  exact not_lt.mpr (add_nonneg h₁ h₂.le)

theorem change_legal (ha : 1 ≤ A) (hb : 1 ≤ B)
    (hw : Legal A B w.2) (hu : Accepts A B w t u) :
    Legal A B (changeLeg t u ∘ w.2) := by
  intro i j hij
  have hn := (Tree.injective ha hb hw).ne hij
  simp only [Function.comp_apply,changeLeg]
  by_cases hi : w.2 i = .inl t
  · have hj : w.2 j ≠ .inl t := fun h => hn (hi.trans h.symm)
    rw [ite_eq_left hi,ite_eq_right hj]
    exact (hu _ (Tree.mem_nodes.mpr ⟨j,rfl⟩) hj).1
  rw [ite_eq_right hi]
  by_cases hj : w.2 j = .inl t
  · rw [ite_eq_left hj]
    exact (hu _ (Tree.mem_nodes.mpr ⟨i,rfl⟩) hi).1.symm
  rw [ite_eq_right hj]
  exact hw hij

theorem change_order (ha : 1 ≤ A) (hb : 1 ≤ B)
    (hc : ClearAt A B w t) (ht : Tree.Near A B (.inl t)) (hu : Accepts A B w t u)
    {i j : Item} (hj : j ∈ Tree.nodes w) :
    Within A B (changeLeg t u i) (changeLeg t u j) ↔ Within A B i j := by
  unfold changeLeg
  by_cases h : j = .inl t
  · subst j
    rw [ite_eq_left rfl,iff_of_false (into_point ha hb _) (into_point ha hb _)]
  rw [ite_eq_right h]
  by_cases h' : i = .inl t
  · subst i
    rw [ite_eq_left rfl]
    exact (hu j hj h).2.trans (admits_near ha hb (hc j hj h) ht).2.symm
  rw [ite_eq_right h']

def redraw (w : Family) (t u : Leg) := draw (kinds w) (changeLeg t u ∘ w.2)

theorem redraw_valid (ha : 1 ≤ A) (hb : 1 ≤ B) (hab : A^2 < B)
    (hw : Legal A B w.2) (hu : Accepts A B w t u) :
    Diagram.Valid A B (redraw w t u) := by
  refine valid_draw ha hb hab (fun i => ?_) (change_legal ha hb hw hu)
  change (changeLeg t u (w.2 i)).marks = (w.2 i).marks
  unfold changeLeg
  split
  · next h => rw [h]; rfl
  rfl

theorem redraw_item (j : Diagram.Branch (form (kinds w))) :
    Tree.item (redraw w t u) j = changeLeg t u (Tree.item (Tree.data w) j) := by
  cases j with
  | inl i =>
    let k := pick (single (kinds w)) i
    change Sum.inl (changeLeg t u (w.2 k)).pin = changeLeg t u (.inl (w.2 k).pin)
    have hm : (w.2 k).marks = 0 := pick_single (kinds w) i
    cases h : w.2 k with
    | inl a =>
      change Sum.inl (changeLeg t u (.inl a)).pin = changeLeg t u (.inl a)
      unfold changeLeg
      split <;> rfl
    | inr a =>
      rw [h] at hm
      exact (Nat.succ_ne_zero _ hm).elim
  | inr i =>
    let k := pick (chained (kinds w)) i
    have hm : (w.2 k).marks ≠ 0 := pick_chained (kinds w) i
    have ht : changeLeg t u (w.2 k) = w.2 k := ite_eq_right
      (fun h => hm ((congrArg Item.marks h).trans rfl))
    rw [Tree.item_draw]
    change Sum.inr ((changeLeg t u (w.2 k)).seat.1,(changeLeg t u (w.2 k)).seat.2,
      (w.2 k).marks - 1) = changeLeg t u (w.2 k)
    rw [ht]
    cases h : w.2 k with
    | inl a => exact (hm ((congrArg Item.marks h).trans rfl)).elim
    | inr a => rfl

theorem redraw_inside (ha : 1 ≤ A) (hb : 1 ≤ B)
    (hc : ClearAt A B w t) (ht : Tree.Near A B (.inl t)) (hu : Accepts A B w t u)
    (i j : Diagram.Branch (form (kinds w))) :
    Diagram.BranchInside A B (redraw w t u) i j ↔
      Diagram.BranchInside A B (Tree.data w) i j := by
  rw [← Tree.item_within,← Tree.item_within,redraw_item,redraw_item]
  refine change_order ha hb hc ht hu ?_
  rw [← Tree.items_draw]
  exact Tree.mem_items.mpr ⟨j,rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized
end
