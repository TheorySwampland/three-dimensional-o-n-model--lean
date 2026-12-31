module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Fragment
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Locate each old item relative to an active mark. Items on a different chain are preserved intact on exactly one side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room

open Metric MeasureTheory
open Volume (Space center dist_center)
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open scoped Classical

variable {A B : ℝ} {q s : Sphere} {w : Family} {i j : Item}
    {k : ℕ} {S : Finset Space} {z : Space}
variable {v : Family} {m n : ℕ} {t : Spacing} {x y : Point 2}

def MarkAt (B : ℝ) (s : Sphere) (k : ℕ) (i : Item) : Prop :=
  ∃ (t : Spacing) (n : ℕ), i = .inr (s.1,t,n) ∧ k ≤ n ∧ s.2.val = t.val * B^k

def Inside (A B : ℝ) (s : Sphere) (i : Item) : Prop :=
  radius (i.center-s.1) + A*i.last B < s.2.val/A

def Outside (A B : ℝ) (s : Sphere) (i : Item) : Prop :=
  A*s.2.val + A*i.last B < radius (i.center-s.1) ∨
    radius (i.center-s.1) + A*s.2.val < i.hole A

theorem MarkAt.bounds (hm : MarkAt B s k i) (h : Ratio A B) :
    i.center = s.1 ∧ i.first ≤ s.2.val ∧ s.2.val ≤ i.last B ∧ i.hole A ≤ s.2.val/A := by
  obtain ⟨t,n,rfl,hk,hs⟩ := hm
  have hf : t.val ≤ s.2.val := by
    rw [hs]
    exact le_mul_of_one_le_right t.property.le (one_le_pow₀ h.large.le)
  exact ⟨rfl,hf,hs.le.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.large.le hk)
    t.property.le),div_le_div_of_nonneg_right hf h.pos.le⟩

theorem MarkAt.position (hm : MarkAt B s k i) (h : Ratio A B) (hj : Free A B j i) :
    Inside A B s j ∨ Outside A B s j := by
  obtain ⟨hc,_,hl,hh⟩ := hm.bounds h
  rcases hj with ha|ha|ha
  · rw [Apart,hc] at ha
    exact Or.inr (Or.inl (by linarith only [ha,mul_le_mul_of_nonneg_left hl h.pos.le]))
  · rw [Within,hc] at ha
    exact Or.inl (ha.trans_le hh)
  rw [Within,hc,radius_flip] at ha
  exact Or.inr (Or.inr ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hl h.pos.le)).trans_lt ha))

theorem Inside.small (hi : Inside A B s i) (h : Ratio A B) :
    radius (i.center-s.1) + i.last B < s.2.val := by
  unfold Inside at hi
  exact (add_le_add le_rfl (le_mul_of_one_le_left (i.last_pos h.large.le).le h.one)).trans_lt
    (hi.trans_le (div_le_self s.2.property.le h.one))

theorem Outside.large (hi : Outside A B s i) (h : Ratio A B) :
    s.2.val < radius (i.center-s.1) ∨ s.2.val < i.first := by
  have hs := le_mul_of_one_le_left s.2.property.le h.one
  rcases hi with ha|ha
  · left
    linarith only [hs,ha,mul_pos h.pos (i.last_pos h.large.le)]
  right
  exact (hs.trans (le_add_of_nonneg_left (radial_pos _ _))).trans_lt
    (ha.trans_le (i.hole_le h.one))

theorem Inside.mem (hi : Inside A B s i) (h : Ratio A B) :
    (s,i) ∈ lowSet ∧ (s,i) ∉ highSet B := by
  have hu := hi.small h
  exact ⟨(add_le_add le_rfl (i.first_le h.large.le)).trans_lt hu,not_lt.mpr hu.le⟩

theorem Outside.mem (hi : Outside A B s i) (h : Ratio A B) :
    (s,i) ∉ lowSet ∧ (s,i) ∈ highSet B := by
  have hu : s.2.val < radius (i.center-s.1) + i.first := by
    rcases hi.large h with hu|hu
    · exact hu.trans_le (le_add_of_nonneg_right i.first_pos.le)
    exact hu.trans_le (le_add_of_nonneg_left (radial_pos _ _))
  exact ⟨not_lt.mpr hu.le,hu.trans_le (add_le_add le_rfl (i.first_le h.large.le))⟩

theorem Inside.low (hi : Inside A B s i) (h : Ratio A B) : lowItem B s i = i := by
  rcases i with x | ⟨x,t,n⟩
  · rfl
  simp only [lowItem,Sum.map_inr]
  split
  · have ht := hi.small h
    have hn : t.val * B^n < s.2.val :=
      (le_add_of_nonneg_left (radial_pos _ _)).trans_lt ht
    have he : below B t.val s.2.val n = n+1 := by
      rw [below,Finset.filter_true_of_mem,Finset.card_range]
      intro j hj
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.large.le
        (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) t.property.le).trans_lt hn
    simp only [he,Nat.add_sub_cancel]
  rfl

theorem Outside.high (hi : Outside A B s i) (h : Ratio A B) :
    highItem B h.base s i = i := by
  rcases i with x | ⟨x,t,n⟩
  · rfl
  simp only [highItem,Sum.map_inr]
  split
  · rename_i hx
    have ht : s.2.val < t.val := by
      rcases hi.large h with hu|hu
      · change s.2.val < radius (x-s.1) at hu
        rw [hx,radial_zero] at hu
        exact False.elim (not_lt.mpr s.2.property.le hu)
      exact hu
    have he : within B t.val s.2.val n = 0 := by
      rw [within,Finset.filter_false_of_mem,Finset.card_empty]
      intro j _
      exact not_le.mpr (ht.trans_le (le_mul_of_one_le_right t.property.le (one_le_pow₀ h.large.le)))
    simp only [he,pow_zero,mul_one,Nat.sub_zero]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room
end
