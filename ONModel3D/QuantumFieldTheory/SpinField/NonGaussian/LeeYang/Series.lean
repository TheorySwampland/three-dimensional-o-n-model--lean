module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Logarithmic derivative of a normalized power series

For a series `p` with constant coefficient one, `powerSum p n` is the
coefficient of degree `n` in `-p'/p`. Each coefficient uses just a finite
moment list. In particular taking it commutes with all the limits in
os/gaussian.md (1), even when the degrees of the polynomials diverge.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang

/-- The negative logarithmic derivative in ordinary (not exponential)
coefficients. Its index is one less than the order of the cumulant. -/
def powerSum (c : ℕ → ℝ) (n : ℕ) : ℝ :=
  -(c (n+1) * ((n : ℝ)+1)) - ∑ i : Fin n, powerSum c i.val * c (n-i.val)
termination_by n
decreasing_by exact i.isLt

theorem powerSum_eq (c : ℕ → ℝ) (n : ℕ) :
    powerSum c n =
      -(c (n+1) * ((n : ℝ)+1)) - ∑ i ∈ Finset.range n, powerSum c i * c (n-i) := by
  rw [powerSum, Fin.sum_univ_eq_sum_range (fun i => powerSum c i * c (n-i))]

theorem continuous_powerSum (n : ℕ) : Continuous (fun c : ℕ → ℝ => powerSum c n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    simp_rw [powerSum_eq _ n]
    exact ((continuous_apply _).mul continuous_const).neg.sub
      (continuous_finsetSum _ fun i hi =>
        (ih i (Finset.mem_range.mp hi)).mul (continuous_apply _))

/-- If all odd coefficients vanish, the logarithmic derivative is odd. -/
theorem powerSum_even {c : ℕ → ℝ} (ho : ∀ k, c (2*k+1) = 0) (n : ℕ) :
    powerSum c (2*n) = 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [powerSum_eq, ho, zero_mul, neg_zero, Finset.sum_eq_zero, sub_zero]
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rcases Nat.even_or_odd i with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [show i = 2*k by omega, ih k (by omega), zero_mul]
    · rw [show 2*n-i = 2*(n-k-1)+1 by omega, ho, mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang
end
