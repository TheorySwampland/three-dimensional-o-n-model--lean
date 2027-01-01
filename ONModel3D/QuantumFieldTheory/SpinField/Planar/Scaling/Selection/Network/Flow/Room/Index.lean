module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Mark
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Response
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The natural-number kernel for marked spheres is supported on the finite enumeration of the original items and their marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room

open Real (exp log)
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Volume (unitVolume unitVolume_pos)
open Filter
open scoped Classical

variable {A B C D E K L M R r d a c ε : ℝ} {k l m n i j : ℕ} {q s : Sphere}
    {u v w : Family}
variable {κ : Type} {F : Frame κ} {b : Fin F.ends.count} {z : Fin w.1}
variable {N : Tuning κ}
open scoped Topology

open Finset

def markSet (w : Family) : Finset ℕ :=
  univ.biUnion fun i : Fin w.1 => (range (w.2 i).marks).image (Nat.pair i.val)

theorem mark_lt_iff (x : Item) (m : ℕ) :
    m < x.marks ↔ 0 < x.marks ∧ m ≤ x.height := by
  rcases x with x|⟨z,a,k⟩
  · change m < 0 ↔ 0 < 0 ∧ m ≤ 0
    omega
  change m < k+1 ↔ 0 < k+1 ∧ m ≤ k
  omega

theorem mark_index (hm : IsMark w m) : (Nat.unpair m).1 < w.1 := by
  by_contra h
  have ht := hm.1
  rw [slot,dite_eq_right h] at ht
  exact Nat.lt_irrefl 0 ht

theorem pair_mark (w : Family) (i : Fin w.1) (n : ℕ) :
    IsMark w (Nat.pair i.val n) ↔ n < (w.2 i).marks := by
  rw [IsMark,slot_eq,Nat.unpair_pair,mark_lt_iff (w.2 i) n]

theorem mem_markSet : m ∈ markSet w ↔ IsMark w m := by
  rw [markSet,mem_biUnion]
  constructor
  · rintro ⟨i,_,hi⟩
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hi
    exact (pair_mark w i n).mpr (mem_range.mp hn)
  intro hm
  let i : Fin w.1 := ⟨(Nat.unpair m).1,mark_index hm⟩
  have he : Nat.pair i.val (Nat.unpair m).2 = m := Nat.pair_unpair _
  refine ⟨i,mem_univ _,mem_image.mpr ⟨_,mem_range.mpr ?_,he⟩⟩
  rw [← pair_mark,he]
  exact hm

theorem markSet_card (w : Family) : (markSet w).card ≤ count w.2 := by
  refine card_biUnion_le.trans (sum_le_sum fun i _ => ?_)
  exact card_image_le.trans_eq (card_range _)

theorem item_expense (B : ℝ) (w : Family) :
    (w.1:ℝ) + count w.2 ≤ expense B w.2 := by
  have hg : 0 ≤ gaps w.2 (breadth B w.2) :=
    Volume.nonneg (fun i => (w.2 i).center) (fun i => (w.2 i).first) _
  rw [expense,Fintype.card_fin]
  linarith only [mul_nonneg (gapRate_pos B).le hg]

theorem point_expense (B : ℝ) (w : Family) :
    (pointCount w:ℝ) ≤ expense B w.2 := by
  have hc : pointCount w ≤ w.1 := by
    rw [pointCount,sift_card]
    refine le_trans (b := ∑ _ : Fin w.1, (1:ℕ)) (sum_le_sum fun _ _ => ?_) (by simp)
    split <;> decide
  exact (Nat.cast_le.mpr hc).trans
    ((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans (item_expense B w))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room
end
