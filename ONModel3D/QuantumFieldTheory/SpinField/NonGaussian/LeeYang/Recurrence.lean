module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Cumulant

/-! Under the equality case of the fourth-moment test, the logarithmic
derivative has just one nonzero coefficient. The resulting recurrence
counts the choice of a partner for the first of the labelled insertions
in os/gaussian.md. It also applies to a test of zero variance. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.HasSplitApproximation

variable {m : ℕ → ℝ}

theorem moment_step (hm : HasSplitApproximation m) (h4 : cumulant m 4 = 0) (n : ℕ) :
    m (n+2) = ((n : ℝ)+1) * m 2 * m n := by
  have hz (j : ℕ) (hj : 2 ≤ j) : powerSum (momentCoeff m) j = 0 := by
    have h := hm.cumulant_zero h4 (n := j+1) (by omega)
    rw [cumulant] at h
    exact (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr j.factorial_ne_zero))
  cases n with
  | zero => simp [hm.mass]
  | succ n =>
    have he := hz (n+2) (by omega)
    rw [powerSum_eq, Finset.sum_eq_single_of_mem 1 (Finset.mem_range.mpr (by omega)),
      hm.powerSum_one, show n+2-1 = n+1 by omega] at he
    · rw [momentCoeff, momentCoeff, Nat.factorial_succ (n+2), Nat.factorial_succ (n+1)] at he
      push_cast at he ⊢
      field_simp at he
      linarith only [he]
    · intro j _ hj
      by_cases h0 : j = 0
      · rw [h0, hm.powerSum_odd_order 0, zero_mul]
      rw [hz j (by omega), zero_mul]

theorem even_moment (hm : HasSplitApproximation m) (h4 : cumulant m 4 = 0) (k : ℕ) :
    m (2*k) = ((2*k).factorial : ℝ) / (2^k * k.factorial) * m 2 ^ k := by
  induction k with
  | zero => simp [hm.mass]
  | succ k ih =>
    rw [Nat.mul_succ, hm.moment_step h4, ih, Nat.factorial_succ (2*k+1),
      Nat.factorial_succ (2*k), Nat.factorial_succ k, pow_succ (2 : ℝ), pow_succ (m 2)]
    push_cast
    field_simp
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.HasSplitApproximation
