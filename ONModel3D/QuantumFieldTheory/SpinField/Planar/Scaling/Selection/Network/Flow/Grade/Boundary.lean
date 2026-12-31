module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Root

/-! An item on the outer side of an actual seam starts outside that seam. This includes the outer remainder of the very chain which supplied the mark. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade

open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Finset
open scoped Classical

variable {A : ℝ} {B : Spacing} {q : Sphere} {w : Family} {m : ℕ} {x : Item}

theorem chosen_item (hB : 1 < B.val) (hm : IsMark w m) :
    ∃ i, (w.2 i).center = (markSphere B w m).1 ∧
      (w.2 i).first ≤ (markSphere B w m).2.val ∧
      (markSphere B w m).2.val ≤ (w.2 i).last B.val := by
  have he : ∃ i, w.2 i = slot w m := by
    have hh := hm.1
    unfold slot at hh ⊢
    split
    · exact ⟨_,rfl⟩
    rename_i hn
    rw [dite_eq_right hn] at hh
    exact (Nat.lt_irrefl 0 hh).elim
  obtain ⟨i,hi⟩ := he
  refine ⟨i,?_⟩
  rw [hi]
  have hh : ∀ y : Item, y.last B.val = y.first * B.val^y.height := by
    rintro (a|a)
    · exact (mul_one _).symm
    rfl
  refine ⟨rfl,le_mul_of_one_le_right (slot w m).first_pos.le (one_le_pow₀ hB.le),?_⟩
  rw [hh]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB.le hm.2) (slot w m).first_pos.le

theorem beyond {b r R : ℝ} {n : ℕ} (hb : 1 ≤ b) (hr : 0 < r)
    (hh : 0 < n - within b r R n) : R < r * b ^ within b r R n := by
  by_contra! he
  have h : range (within b r R n + 1) ⊆ (range (n+1)).filter (fun i => r*b^i ≤ R) := by
    intro i hi
    rw [mem_range] at hi
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb (Nat.le_of_lt_succ hi)) hr.le).trans he⟩
  have hc := card_le_card h
  rw [card_range] at hc
  exact Nat.not_succ_le_self _ hc

theorem outside (hA : 1 ≤ A) (hB : 1 < B.val) (hw : Legal A B w.2) (hm : IsMark w m)
    (i : Fin w.1) (hi : (markSphere B w m,w.2 i) ∈ highSet B.val)
    (hh : 0 < (highItem B.val B.property (markSphere B w m) (w.2 i)).height) :
    (markSphere B w m).2.val ≤
      radius ((highItem B.val B.property (markSphere B w m) (w.2 i)).center -
        (markSphere B w m).1) + (highItem B.val B.property (markSphere B w m) (w.2 i)).first := by
  let s := markSphere B w m
  by_cases hc : (w.2 i).center = s.1
  · generalize w.2 i = y at hc hh ⊢
    rcases y with a|⟨v,r,n⟩
    · exact (Nat.lt_irrefl 0 hh).elim
    change v = (markSphere B w m).1 at hc
    simp only [highItem,Sum.map_inr,ite_eq_left hc] at hh ⊢
    exact (beyond hB.le r.property hh).le.trans (le_add_of_nonneg_left (Mobius.radius_nonneg _))
  have he : highItem B.val B.property s (w.2 i) = w.2 i := by
    generalize w.2 i = y at hc ⊢
    rcases y with a|⟨v,r,n⟩
    · rfl
    change v ≠ s.1 at hc
    simp [highItem,hc]
  change highItem B.val B.property (markSphere B w m) (w.2 i) = _ at he
  rw [he]
  obtain ⟨j,hj,hf,hl⟩ := chosen_item hB hm
  have hn : i ≠ j := fun e => hc (by rw [e]; exact hj)
  change s.2.val < radius ((w.2 i).center - s.1) + (w.2 i).last B.val at hi
  have hp := le_mul_of_one_le_left ((w.2 i).last_pos hB.le).le hA
  rcases hw hn with h|h|h
  · rw [Apart,hj] at h
    have hp' := le_mul_of_one_le_left ((w.2 j).last_pos hB.le).le hA
    exact ((hl.trans hp').trans
      (le_add_of_nonneg_left (((w.2 i).last_pos hB.le).le.trans hp))).trans
      (h.le.trans (le_add_of_nonneg_right (w.2 i).first_pos.le))
  · rw [Within,hj] at h
    exact (hi.not_ge ((add_le_add_right hp _).trans
      (h.le.trans (((w.2 j).hole_le hA).trans hf)))).elim
  exact (hl.trans (last_lt_first hA hB h).le).trans (le_add_of_nonneg_left (Mobius.radius_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade
end
