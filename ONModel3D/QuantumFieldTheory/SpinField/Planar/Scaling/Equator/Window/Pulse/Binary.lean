module

public import UniqueCFT.Entropy.WordMerge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Any two binary pulse words with the same endpoint are related by
opposite adjacent swaps. To move an initial X to the front, pay for each
leftward move by an XY further to the right. The area identity guarantees
that this second pair is available. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse

open UniqueCFT.Entropy UniqueCFT.Entropy.PulseWord

/-- Allowed changes of binary words, with arbitrary surrounding letters. -/
inductive Moves : PulseWord → PulseWord → Prop
  | refl (p) : Moves p p
  | symm {p q} : Moves p q → Moves q p
  | trans {p q r} : Moves p q → Moves q r → Moves p r
  | cons (i : Bool) {p q} : Moves p q → Moves (i :: p) (i :: q)
  | pair (a w b) :
      Moves (a ++ (xy ++ w ++ yx) ++ b) (a ++ (yx ++ w ++ xy) ++ b)

namespace Moves

variable {p q : PulseWord}

private theorem same_symm (h : Same p q) : Same q p :=
  ⟨h.length.symm, h.charge.symm, h.area.symm⟩

theorem same (h : Moves p q) : Same p q := by
  induction h with
  | refl => exact ⟨rfl, rfl, rfl⟩
  | symm _ ih => exact same_symm ih
  | trans _ _ h₁ h₂ => exact h₁.trans h₂
  | cons i _ ih => simpa only [List.singleton_append, List.append_nil] using ih.wrap [i] []
  | pair a w b => exact (same_pair w).wrap a b

/-- Number of Y-before-X pairs. -/
def inversions : PulseWord → ℕ
  | [] => 0
  | true :: w => inversions w
  | false :: w => inversions w + w.count true

private theorem area_eq (w : PulseWord) :
    area w = (w.count true : ℤ) ^ 2 - (w.count false : ℤ) ^ 2 +
      2 * w.count true * (w.count false : ℤ) - 4 * inversions w := by
  induction w with
  | nil => simp [area, inversions]
  | cons b w ih =>
    rw [area, ih, ← count_sum w]
    cases b <;> simp [inversions, sign] <;> ring

private theorem counts (h : Same p q) : p.count true = q.count true ∧
    p.count false = q.count false ∧ inversions p = inversions q := by
  have hp := count_sum p
  have hq := count_sum q
  have hl := h.length
  have hc := h.charge
  unfold charge at hc
  have ht : p.count true = q.count true := by omega
  have hf : p.count false = q.count false := by omega
  have ha := h.area
  rw [area_eq, area_eq, ht, hf] at ha
  exact ⟨ht, hf, by omega⟩

private theorem inversions_le (w : PulseWord) :
    inversions w ≤ w.count true * w.count false := by
  induction w with
  | nil => simp [inversions]
  | cons b w ih => cases b <;> simp [inversions, Nat.mul_succ, Nat.succ_mul] <;> omega

private theorem first_false (h : 0 < p.count false) :
    ∃ a b : PulseWord, true :: p = a ++ xy ++ b := by
  induction p with
  | nil => simp at h
  | cons i w ih =>
    cases i
    · exact ⟨[], w, rfl⟩
    · obtain ⟨a, b, he⟩ := ih (by simpa using h)
      exact ⟨true :: a, b, congrArg (List.cons true) he⟩

private theorem has_xy (h : inversions p < p.count true * p.count false) :
    ∃ a b : PulseWord, p = a ++ xy ++ b := by
  induction p with
  | nil => simp at h
  | cons i w ih =>
    cases i
    · obtain ⟨a, b, he⟩ := ih (by simpa [inversions, Nat.mul_succ] using h)
      exact ⟨false :: a, b, congrArg (List.cons false) he⟩
    · apply first_false
      by_contra! hz
      simp [Nat.eq_zero_of_le_zero hz] at h

private theorem first_true (h : 0 < p.count true) :
    ∃ (n : ℕ) (w : PulseWord), p = Y n ++ true :: w := by
  induction p with
  | nil => simp at h
  | cons i w ih =>
    cases i
    · obtain ⟨n, u, he⟩ := ih (by simpa using h)
      exact ⟨n + 1, u, by simp only [he, Y, List.replicate_succ, List.cons_append]⟩
    · exact ⟨0, w, rfl⟩

private theorem inversions_Y (n : ℕ) (w : PulseWord) :
    inversions (Y n ++ w) = inversions w + n * w.count true := by
  induction n with
  | zero => simp [Y]
  | succ n ih =>
    have he : Y (n + 1) = false :: Y n := List.replicate_succ
    rw [he, List.cons_append, inversions, ih]
    simp [Y, List.count_replicate, Nat.succ_mul, add_assoc]

private theorem bring (n : ℕ) {w : PulseWord}
    (h : Same (Y n ++ true :: w) (true :: q)) :
    ∃ r, Moves (Y n ++ true :: w) (true :: r) := by
  induction n generalizing w with
  | zero => exact ⟨w, .refl _⟩
  | succ n ih =>
    have hxy : inversions w < w.count true * w.count false := by
      obtain ⟨ht, hf, he⟩ := counts h
      rw [inversions_Y] at he
      simp [Y, List.count_replicate, inversions] at ht hf he
      have hb := inversions_le q
      rw [← he, ← ht, ← hf] at hb
      nlinarith only [hb, Nat.zero_le n]
    obtain ⟨a, b, rfl⟩ := has_xy hxy
    have hm : Moves (Y (n+1) ++ true :: (a ++ xy ++ b))
        (Y n ++ true :: false :: (a ++ yx ++ b)) := by
      rw [show Y (n+1) = Y n ++ [false] from List.replicate_succ']
      simpa only [xy, yx, List.append_assoc, List.cons_append, List.nil_append] using
        (Moves.pair (Y n) a b).symm
    obtain ⟨r, hr⟩ := ih ((same_symm hm.same).trans h)
    exact ⟨r, hm.trans hr⟩

private theorem head_true (h : Same p (true :: q)) :
    ∃ r, Moves p (true :: r) := by
  have hpos : 0 < p.count true := by rw [(counts h).1]; simp
  obtain ⟨n, w, rfl⟩ := first_true hpos
  exact bring n h

private theorem tail {i : Bool} (h : Same (i :: p) (i :: q)) : Same p q := by
  have hl : p.length = q.length := Nat.succ.inj h.length
  exact ⟨hl, by simpa only [charge_cons, add_left_inj] using h.charge,
    by simpa only [area, hl, add_left_inj] using h.area⟩

/-- The paired swaps generate every equality of binary endpoints, even
when the common endpoint has nonzero charge or area. -/
theorem of_same (h : Same p q) : Moves p q := by
  suffices ∀ n : ℕ, ∀ p q : PulseWord, p.length = n → Same p q → Moves p q from
    this p.length p q rfl h
  intro n
  induction n with
  | zero =>
    intro p q hp h
    have hq := h.length.symm.trans hp
    rw [List.length_eq_zero_iff.mp hp, List.length_eq_zero_iff.mp hq]
    exact .refl _
  | succ n ih =>
    intro p q hp h
    have hq := h.length.symm.trans hp
    cases p with
    | nil => simp at hp
    | cons i p =>
      cases q with
      | nil => simp at hq
      | cons j q =>
        have hn := Nat.succ.inj hp
        cases i
        · cases j
          · exact .cons false (ih p q hn (tail h))
          obtain ⟨r, hr⟩ := head_true h
          have he := tail ((same_symm hr.same).trans h)
          exact hr.trans (.cons true (ih r q (he.length.trans (Nat.succ.inj hq)) he))
        · obtain ⟨r, hr⟩ := head_true (same_symm h)
          exact (Moves.cons true (ih p r hn (tail (h.trans hr.same)))).trans hr.symm

end Moves

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse
