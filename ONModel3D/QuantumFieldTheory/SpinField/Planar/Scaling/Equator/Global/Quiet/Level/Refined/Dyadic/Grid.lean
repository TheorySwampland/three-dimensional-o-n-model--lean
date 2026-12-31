module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Dyadic.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Section.Support
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Every new circle at either adjacent dyadic resolution has
a radius divisible by the finer spacing. Two such circles are
either identical or separated in parameter space by that spacing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Dyadic

open Filter MeasureTheory Set
open scoped ENNReal Topology

variable {R t s : ℝ} {n k : ℕ}

open Refined.Section (Axis Allowed)
variable {c d : ℂ} {i j : ℂ × ℝ} {K : Finset (ℂ × ℝ)}

theorem axis_separated (hc : Axis c) (hd : Axis d) (hne : c ≠ d) : 1 ≤ dist c d := by
  rw [dist_eq_norm]
  have hr := Complex.abs_re_le_norm (c-d)
  have hi := Complex.abs_im_le_norm (c-d)
  rcases hc with rfl|rfl|rfl <;> rcases hd with rfl|rfl|rfl <;>
    norm_num at hne <;> norm_num at hr hi ⊢ <;> linarith only [hr,hi]

theorem multiple (h : Allowed (2*s) s i) : ∃ k : ℕ, 0 < k ∧ i.2 = k*s := by
  obtain ⟨k,hk|hk⟩ := h.2.2
  · have hp : 0 < k := by
      by_contra! hn
      have hz : k = 0 := Nat.eq_zero_of_le_zero hn
      simp [hz] at hk
      exact h.2.1.ne hk.symm
    refine ⟨k*2,Nat.mul_pos hp (by decide),?_⟩
    rw [hk,Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
  refine ⟨k,?_,hk⟩
  by_contra! hn
  have hz : k = 0 := Nat.eq_zero_of_le_zero hn
  simp [hz] at hk
  exact h.2.1.ne hk.symm

theorem radius (hs : 0 < s) (h : Allowed (2*s) s i) : s ≤ i.2 := by
  obtain ⟨k,hk,he⟩ := multiple h
  rw [he]
  exact le_mul_of_one_le_left hs.le (by exact_mod_cast (show 1 ≤ k from hk))

private theorem gap (hs : 0 < s) (h : Allowed (2*s) s i) (g : Allowed (2*s) s j)
    (hl : i.2 < j.2) : s ≤ j.2 - i.2 := by
  obtain ⟨k,_,hk⟩ := multiple h
  obtain ⟨l,_,hl'⟩ := multiple g
  rw [hk,hl'] at hl
  have he : k < l := by exact_mod_cast (mul_lt_mul_iff_left₀ hs).mp hl
  have hd : (k:ℝ)+1 ≤ l := by exact_mod_cast (Nat.succ_le_of_lt he)
  rw [hk,hl']
  linarith only [mul_le_mul_of_nonneg_right hd hs.le]

theorem separated (hs : 0 < s) (hu : s ≤ 1) (h : Allowed (2*s) s i)
    (g : Allowed (2*s) s j) (he : i ≠ j) : s ≤ dist i j := by
  rw [Prod.dist_eq,Real.dist_eq]
  by_cases hc : i.1 = j.1
  · refine le_max_of_le_right ?_
    have hd : i.2 ≠ j.2 := fun ht => he (Prod.ext hc ht)
    rcases hd.lt_or_gt with hl|hl
    · rw [abs_sub_comm,abs_of_pos (sub_pos.mpr hl)]
      exact gap hs h g hl
    rw [abs_of_pos (sub_pos.mpr hl)]
    exact gap hs g h hl
  exact le_max_of_le_left (hu.trans (axis_separated h.1 g.1 hc))

def Spaced (K : Finset (ℂ × ℝ)) (s : ℝ) : Prop :=
  (∀ i ∈ K, s^4 ≤ i.2) ∧
    (∀ i ∈ K, ∀ j ∈ K, i ≠ j → s^4 ≤ dist i j) ∧
    ∀ i ∈ K, ∀ k : ℕ, 0 < k → s^4 ≤ |i.2-k*s|

theorem Spaced.cross (h : Spaced K s) (hi : i ∈ K) (hj : Allowed (2*s) s j) :
    s^4 ≤ dist i j := by
  obtain ⟨k,hk,he⟩ := multiple hj
  rw [Prod.dist_eq,Real.dist_eq,he]
  exact le_max_of_le_right (h.2.2 i hi k hk)

theorem fourth_le (hs : 0 < s) (hu : s ≤ 1) : s^4 ≤ s := by
  simpa using (pow_le_pow_of_le_one hs.le hu (by decide : 1 ≤ 4))

theorem Spaced.union (h : Spaced K s) (hs : 0 < s) (hu : s ≤ 1)
    (hi : i ∈ K ∨ Allowed (2*s) s i) (hj : j ∈ K ∨ Allowed (2*s) s j)
    (hne : i ≠ j) : s^4 ≤ dist i j := by
  rcases hi with hi|hi <;> rcases hj with hj|hj
  · exact h.2.1 _ hi _ hj hne
  · exact h.cross hi hj
  · rw [dist_comm]
    exact h.cross hj hi
  exact (fourth_le hs hu).trans (separated hs hu hi hj hne)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Dyadic
