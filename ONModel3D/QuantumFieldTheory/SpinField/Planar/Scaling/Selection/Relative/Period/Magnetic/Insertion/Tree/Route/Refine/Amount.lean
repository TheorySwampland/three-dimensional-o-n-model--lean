module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Refine.Parent

/-! Counting selected legs upward through the tree agrees with simply counting them in the original diagram. Each non-root weight occurs once in the child sums. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route.Refine

open Finset
open Network.Flow (Item Family Sphere Within Legal Free)
open Network.Flow.Mark.Tree (children mem_children child_inside product branch_induction
  position Old nodes mem_nodes parent nested smaller)
open Network.Flow.Room (Ratio)
open Critical (Spacing)
open scoped Classical

variable {A B : ℝ} {s : Finset Item} {i j : Item} {p : Option Item} {w : Family}

theorem sum_children (h : LegalSet A B s) (r : Item → ℕ) :
    ∑ p ∈ parents s, ∑ i ∈ children A B s p, r i = ∑ i ∈ s, r i := by
  simp only [children,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  obtain ⟨p,hp,ht⟩ := parent_exists h.ratio s i
  rw [sum_eq_single_of_mem p hp,ite_eq_left ht]
  exact fun q _ hn => ite_eq_right (fun hq => hn (parent_unique h hq ht))

def weight (a : Item → ℕ) (i : Item) (r : Multiplicative ℕ) :=
  Multiplicative.ofAdd (a i) * r

def amount (A B : ℝ) (s : Finset Item) (a : Item → ℕ) (i : Item) : ℕ :=
  (states (weight a) A B s i).toAdd

theorem amount_eq (h : Ratio A B) (a : Item → ℕ) (hi : i ∈ s) :
    amount A B s a i = a i + ∑ j ∈ children A B s (some i), amount A B s a j := by
  rw [amount,solves _ h.one h.large.le i hi]
  change a i + (∏ j ∈ children A B s (some i), states (weight a) A B s j).toAdd = _
  rw [toAdd_prod]
  rfl

theorem total_amount (h : LegalSet A B s) (a : Item → ℕ) :
    ∑ i ∈ children A B s none, amount A B s a i = ∑ i ∈ s, a i := by
  let r := amount A B s a
  have hs := sum_children h r
  rw [parents,sum_insert (by simp),sum_image ((Option.some_injective Item).injOn)] at hs
  have he : ∑ i ∈ s, r i =
      ∑ i ∈ s, a i + ∑ i ∈ s, ∑ j ∈ children A B s (some i), r j := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun _ hi => amount_eq h.ratio a hi
  exact Nat.add_right_cancel (hs.trans he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route.Refine
end
