module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Period.Definition
import Mathlib.Tactic.Abel
import Mathlib.Tactic.SplitIfs

/-! # Geometry of the two periodic mirrors -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period

namespace Convex

variable {L s : ℕ} {B H : Type}

/-- The shifts zero and one give the site and bond mirrors, respectively. -/
def rev (s : ℕ) (t : Time L) : Time L := -t-s

@[simp] theorem rev_rev (s : ℕ) (t : Time L) : rev s (rev s t) = t := by
  unfold rev
  abel

theorem rev_step (s : ℕ) (t : Time L) : rev s (t+1) = rev s t - 1 := by
  unfold rev
  abel

def flip (L s : ℕ) (B : Type) : Equiv.Perm (Vertex L B) where
  toFun x := (rev s x.1,x.2)
  invFun x := (rev s x.1,x.2)
  left_inv x := by simp
  right_inv x := by simp

@[simp] theorem flip_apply (s : ℕ) (x : Vertex L B) :
    flip L s B x = (rev s x.1,x.2) := rfl

theorem flip_flip (s : ℕ) : Function.Involutive (flip L s B) := by
  intro x
  simp

def back (s : ℕ) : Edge L B H → Edge L B H
  | (t,.inl z) => (rev s (t+1), .inl z)
  | (t,.inr h) => (rev s t, .inr h)

theorem back_back (s : ℕ) : Function.Involutive (back (L := L) (B := B) (H := H) s) := by
  rintro ⟨t,z|h⟩
  · simp only [back, rev_step]
    unfold rev
    congr 1
    abel
  · simp [back]

def edgeFlip (L s : ℕ) (B H : Type) : Equiv.Perm (Edge L B H) :=
  (back_back s).toPerm

variable [NeZero L]

def half (L s : ℕ) [NeZero L] (B : Type) [Fintype B] : Finset (Vertex L B) :=
  Finset.univ.filter fun p => p.1.val+s ≤ L

@[simp] theorem mem_half [Fintype B] {x : Vertex L B} :
    x ∈ half L s B ↔ x.1.val+s ≤ L := by simp [half]

theorem val_rev (hs : s ≤ 1) (t : Time L) :
    (rev s t).val = if t.val+s=0 then 0 else 2*L-(t.val+s) := by
  have ht := t.val_lt
  by_cases h : t.val+s=0
  · have he : t = 0 := ZMod.val_injective _ (by rw [ZMod.val_zero]; omega)
    rw [ite_eq_left h, rev, he, show s = 0 by omega]
    simp
  have he : ((2*L-(t.val+s) : ℕ) : Time L) = rev s t := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_add, ZMod.natCast_zmod_val]
    unfold rev
    abel
  rw [ite_eq_right h, ← he, ZMod.val_natCast_of_lt (by omega)]

theorem next_cases (t : Time L) :
    (t+1).val = t.val+1 ∨ ((t+1).val = 0 ∧ t.val+1 = 2*L) := by
  have ht := t.val_lt
  have he : ((t.val+1 : ℕ) : Time L) = t+1 := by rw [Nat.cast_add_one, ZMod.natCast_zmod_val]
  by_cases h : t.val+1 < 2*L
  · left
    rw [← he, ZMod.val_natCast_of_lt h]
  right
  have hh : t.val+1 = 2*L := by omega
  exact ⟨by rw [← he, hh, ZMod.natCast_self,ZMod.val_zero],hh⟩

theorem either_half [Fintype B] (hs : s ≤ 1) (x : Vertex L B) :
    x ∈ half L s B ∨ flip L s B x ∈ half L s B := by
  simp only [mem_half, flip_apply, val_rev hs]
  have hp := NeZero.pos L
  split <;> omega

theorem common_fixed [Fintype B] (hs : s ≤ 1) (x : Vertex L B)
    (hx : x ∈ half L s B) (hy : flip L s B x ∈ half L s B) :
    flip L s B x = x := by
  refine Prod.ext ?_ rfl
  apply ZMod.val_injective
  simp only [mem_half, flip_apply, val_rev hs] at hx hy ⊢
  split_ifs at hy ⊢ <;> omega

private theorem crossing (hs : s ≤ 1) (t : Time L)
    (h : ¬ (t.val+s ≤ L ∧ (t+1).val+s ≤ L))
    (h' : ¬ ((rev s t).val+s ≤ L ∧ (rev s (t+1)).val+s ≤ L)) :
    rev s t = t+1 := by
  have hp := NeZero.pos L
  have ht := next_cases t
  apply ZMod.val_injective
  simp only [val_rev hs] at h' ⊢
  split_ifs at h' ⊢ <;> omega

variable [Fintype B]

def inside (s : ℕ) (u v : H → B) (e : Edge L B H) : Prop :=
  start u e ∈ half L s B ∧ stop v e ∈ half L s B

theorem outside_edge (hs : s ≤ 1) (u v : H → B) (e : Edge L B H)
    (h : ¬ inside s u v e) (h' : ¬ inside s u v (back s e)) :
    flip L s B (start u e) = stop v e := by
  rcases e with ⟨t,z|i⟩
  · change (rev s t,z) = (t+1,z)
    have hx : ¬ (t.val+s ≤ L ∧ (t+1).val+s ≤ L) := by
      simpa only [inside, start, stop, Sum.elim_inl, mem_half] using h
    refine Prod.ext (crossing hs t hx ?_) rfl
    simp only [inside,back,start,stop,Sum.elim_inl,mem_half] at h'
    rw [show rev s (t+1)+1 = rev s t by rw [rev_step,sub_add_cancel]] at h'
    exact fun hg => h' hg.symm
  · have he := either_half hs (t,u i)
    simp only [inside,back,start,stop,Sum.elim_inr,mem_half,and_self,flip_apply] at h h' he
    exact False.elim (he.elim h h')

end Convex

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period
end
