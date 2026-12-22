module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Bound
import Mathlib.Tactic.Ring

/-!
# A closed condition on a one-component moment sequence

The real part of the Fourier transform reads the even moments with
alternating signs. Odd moments vanish separately. The condition is closed
in the product topology on all moments, including moment zero.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang

open Polynomial

/-- Taylor coefficients for the variable with moments `m`. -/
def momentCoeff (m : ℕ → ℝ) (n : ℕ) : ℝ := m n / n.factorial

/-- Real Taylor coefficients with Fourier phase `-I`. -/
def charCoeff (m : ℕ → ℝ) (n : ℕ) : ℝ := ((-Complex.I)^n).re * momentCoeff m n

theorem charCoeff_even (m : ℕ → ℝ) (k : ℕ) :
    charCoeff m (2*k) = (-1)^k * momentCoeff m (2*k) := by
  rw [charCoeff, pow_mul, neg_sq, Complex.I_sq,
    ← Complex.ofReal_one, ← Complex.ofReal_neg, ← Complex.ofReal_pow, Complex.ofReal_re]

theorem charCoeff_odd (m : ℕ → ℝ) (k : ℕ) : charCoeff m (2*k+1) = 0 := by
  rw [charCoeff, pow_succ, pow_mul, neg_sq, Complex.I_sq, ← Complex.ofReal_one,
    ← Complex.ofReal_neg, ← Complex.ofReal_pow]
  rw [Complex.mul_re, Complex.ofReal_im, Complex.neg_re, Complex.I_re, neg_zero,
    mul_zero, zero_mul, sub_zero, zero_mul]

/-- An even transform approximated coefficientwise by normalized real
polynomials with only real roots. -/
structure HasSplitApproximation (m : ℕ → ℝ) : Prop where
  odd : ∀ k : ℕ, m (2*k+1) = 0
  coeff : charCoeff m ∈ splitClosure

theorem isClosed_hasSplitApproximation : IsClosed {m | HasSplitApproximation m} := by
  have h : {m | HasSplitApproximation m} =
      (⋂ k : ℕ, {m : ℕ → ℝ | m (2*k+1) = 0}) ∩ (charCoeff ⁻¹' splitClosure) := by
    ext m
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage]
    exact ⟨fun hm => ⟨hm.odd,hm.coeff⟩, fun hm => ⟨hm.1,hm.2⟩⟩
  rw [h]
  refine (isClosed_iInter fun k => isClosed_eq (continuous_apply _) continuous_const).inter ?_
  exact isClosed_closure.preimage (continuous_pi fun n =>
    continuous_const.mul ((continuous_apply n).div_const _))

variable {m : ℕ → ℝ}

theorem HasSplitApproximation.mass (hm : HasSplitApproximation m) : m 0 = 1 := by
  have hc : charCoeff m 0 = 1 := by
    refine closure_minimal ?_ (isClosed_eq (continuous_apply 0) continuous_const) hm.coeff
    rintro _ ⟨p,_,h0,rfl⟩
    exact (coeff_zero_eq_eval_zero p).trans h0
  simpa [charCoeff,momentCoeff] using hc

/-- Rotate the generating function in the formal logarithmic derivative.
This identifies the reciprocal-root sums with ordinary cumulants. -/
theorem HasSplitApproximation.rotate (hm : HasSplitApproximation m) (n : ℕ) :
    (powerSum (charCoeff m) n : ℂ) = (-Complex.I)^(n+1) * (powerSum (momentCoeff m) n : ℂ) := by
  have hc (k : ℕ) : (charCoeff m k : ℂ) = (-Complex.I)^k * (momentCoeff m k : ℂ) := by
    rcases Nat.even_or_odd k with ⟨j,hj⟩ | ⟨j,hj⟩
    · rw [show k = 2*j by omega, charCoeff_even, Complex.ofReal_mul, Complex.ofReal_pow,
        Complex.ofReal_neg, Complex.ofReal_one, pow_mul, neg_sq, Complex.I_sq]
    · rw [hj, charCoeff_odd, momentCoeff, hm.odd, zero_div, Complex.ofReal_zero, mul_zero]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [powerSum_eq, powerSum_eq (momentCoeff m), Complex.ofReal_sub, Complex.ofReal_neg,
      Complex.ofReal_mul, hc, Complex.ofReal_sum, Complex.ofReal_sub, Complex.ofReal_neg,
      Complex.ofReal_mul, Complex.ofReal_sum, mul_sub, Finset.mul_sum]
    refine congrArg₂ (· - ·) (by ring) (Finset.sum_congr rfl fun i hi => ?_)
    have hi' := Finset.mem_range.mp hi
    rw [Complex.ofReal_mul, ih i hi', hc, Complex.ofReal_mul, mul_mul_mul_comm, ← pow_add,
      show i+1+(n-i) = n+1 by omega]

theorem HasSplitApproximation.abs_powerSum (hm : HasSplitApproximation m) (n : ℕ) :
    |powerSum (momentCoeff m) n| = |powerSum (charCoeff m) n| := by
  simpa [norm_mul, norm_pow] using (congrArg norm (hm.rotate n)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang
end
