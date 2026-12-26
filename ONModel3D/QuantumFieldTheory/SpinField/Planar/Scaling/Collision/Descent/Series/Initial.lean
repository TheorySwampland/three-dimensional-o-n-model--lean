module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent.Series.Column

/-! With no long edge the two short-edge weights factor. Summing
the second multiplicity evaluates its polynomial at the real parameter,
leaving the first polynomial unchanged up to this scalar. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent

open Stable Polynomial

variable {d : ℕ} {F : Data Bool}

theorem base_pow_degree (hd : 0 < d) : (base d ^ d).natDegree = d := by
  have hne : (d : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_pos.mpr hd).ne'
  rw [natDegree_pow, base, natDegree_add_eq_right_of_natDegree_lt, natDegree_C_mul hne,
    natDegree_X, mul_one]
  rw [natDegree_one, natDegree_C_mul hne, natDegree_X]
  exact Nat.zero_lt_one

variable (h : Strip d F)
  (hs : ∀ i, i ≤ d → entry F i 0 0 i = (i.factorial : ℝ) ^ 2 * (base d ^ d).coeff i)
  (hf : ∀ m n, m ≤ d → n ≤ d →
    entry F m n n m = entry F m 0 0 m * entry F n 0 0 n)
include hs hf

theorem weight_zero {m n : ℕ} (hm : m ≤ d) (hn : n ≤ d) :
    weight F 0 m n = (base d ^ d).coeff m * (base d ^ d).coeff n := by
  rw [weight, zero_add, zero_add, hf m n hm hn, hs m hm, hs n hn]
  apply (div_eq_iff (by positivity)).mpr
  ring

include h

theorem Strip.initial (t : ℝ) :
    column d F t 0 = C ((base d ^ d).eval t) * base d ^ d := by
  have hd := base_pow_degree h.pos
  ext m
  rw [coeff_C_mul]
  by_cases hm : m ≤ d
  · rw [column_coeff d F t 0 hm, Nat.sub_zero, eval_eq_sum_range, hd, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [weight_zero hs hf hm (Nat.le_of_lt_succ (Finset.mem_range.mp hn))]
    ac_rfl
  · have hlt := lt_of_not_ge hm
    rw [coeff_eq_zero_of_natDegree_lt ((column_degree d F t 0).trans_lt hlt),
      coeff_eq_zero_of_natDegree_lt (hd.trans_lt hlt), mul_zero]

theorem Strip.initial_coeff (t : ℝ) :
    (column d F t 0).coeff 0 = (base d ^ d).eval t := by
  rw [h.initial hs hf t, coeff_C_mul, coeff_zero_eq_eval_zero]
  simp [base]

theorem Strip.initial_ne {t : ℝ} (ht : t ≠ -(d : ℝ)) : (column d F t 0).coeff 0 ≠ 0 := by
  rw [h.initial_coeff hs hf t, eval_pow, base, eval_add, eval_one, eval_mul, eval_C, eval_X]
  apply pow_ne_zero
  intro e
  have hd : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr h.pos).ne'
  have hh := congrArg ((d : ℝ) * ·) e
  rw [mul_add, mul_one, ← mul_assoc, mul_inv_cancel₀ hd, one_mul, mul_zero, add_comm] at hh
  exact ht (add_eq_zero_iff_eq_neg.mp hh)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent
