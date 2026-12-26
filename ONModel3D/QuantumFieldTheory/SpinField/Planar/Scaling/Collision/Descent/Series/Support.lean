module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent.Series.Definition

/-! The absent short edge restricts the support of a two-label table.
Only the symmetry of the final physical table is used to exchange weights. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent

open Stable
open Removal (mark_erase)

variable {d : ℕ} {F : Data Bool}

@[simp] theorem count_row_true (i j : ℕ) : (row i j).count true = i := by
  simp [row, List.count_replicate]

@[simp] theorem count_row_false (i j : ℕ) : (row i j).count false = j := by
  simp [row, List.count_replicate]

@[simp] theorem length_row (i j : ℕ) : (row i j).length = i + j := by
  simp [row]

/-- A positive short leg can only be removed against a negative long leg.
After any other nonzero removal the same strict excess persists. -/
theorem Strip.excess (h : Strip d F) {p n : List Bool}
    (he : n.count true < p.count false) : F p n = 0 := by
  induction p generalizing n with
  | nil => simp at he
  | cons a p ih =>
    have hr := h.remove a p n
    rw [mark_erase _ (fun _ _ _ hm => by rw [h.symmetric.perm (.refl p) hm])] at hr
    have hz : (F (a::p) n).re ≤ 0 := by
      refine hr.trans_eq (List.sum_eq_zero ?_)
      intro x hx
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
      by_cases hh : a = false ∧ b = false
      · simp only [hh.1, hh.2, h.missing, Complex.zero_re, zero_mul]
      have hcount : (n.erase b).count true < p.count false := by
        have hn := (List.perm_cons_erase hb).count_eq true
        cases a <;> cases b <;> simp at hh he hn ⊢ <;> omega
      rw [ih hcount, Complex.zero_re, mul_zero]
    rw [h.symmetric.real (a::p) n, hz.antisymm (h.nonneg _ _), Complex.ofReal_zero]

/-- Neutrality converts the opposite excess into the first one. -/
theorem Strip.excess_right (h : Strip d F) {p n : List Bool}
    (he : p.count true < n.count false) : F p n = 0 := by
  by_cases hl : p.length = n.length
  · apply h.excess
    have hp := p.count_true_add_count_false
    have hn := n.count_true_add_count_false
    omega
  exact h.symmetric.neutral p n hl

theorem Strip.capped (h : Strip d F) : Capped (2*d) F := by
  intro p n hl
  by_cases hp : d < p.count true
  · exact h.left p n hp
  by_cases hn : d < n.count true
  · exact h.right p n hn
  rcases hl with hl|hl
  · apply h.excess
    have := p.count_true_add_count_false
    omega
  apply h.excess_right
  have := n.count_true_add_count_false
  omega

theorem Strip.entry_zero (h : Strip d F) {i j k l : ℕ}
    (he : i > d ∨ k > d ∨ j > k ∨ l > i ∨ i + j ≠ k + l) :
    entry F i j k l = 0 := by
  have hz : F (row i j) (row k l) = 0 := by
    rcases he with he|he|he|he|he
    · exact h.left _ _ (by simpa only [count_row_true] using he)
    · exact h.right _ _ (by simpa only [count_row_true] using he)
    · exact h.excess (by simpa only [count_row_true, count_row_false] using he)
    · exact h.excess_right (by simpa only [count_row_true, count_row_false] using he)
    · exact h.symmetric.neutral _ _ (by simpa only [length_row] using he)
  rw [entry, hz, Complex.zero_re]

theorem weight_symm (hF : ∀ p n, F p n = F n p) (j m n : ℕ) :
    weight F j m n = weight F j n m := by
  rw [weight, weight, entry, entry, hF (row (j+m) n)]
  congr 1
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent
