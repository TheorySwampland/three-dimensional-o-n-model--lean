module

public import ONModel3D.StatisticalMechanics.LeeYang.Damping
public import ONModel3D.StatisticalMechanics.LeeYang.Laguerre
public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Even Taylor coefficients from the moment recurrence and the
Laguerre approximation, continuity/cone-source.md, lines 48–67. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

variable {N : ℕ+} {M : ℕ → ℂ} {q : ℂ}
  (h0 : M 0 = 1)
  (hs : ∀ n : ℕ, ((N.val : ℂ) + n) * M (n+2) = ((n : ℂ)+1) * q * M n)

include h0 hs

private theorem moment_cross (j : ℕ) :
    M (2*j) * ((j.factorial : ℂ) * Complex.ofReal ((ascPochhammer ℝ j).eval (N.val/2 : ℝ))) =
      (q/4)^j * ((2*j).factorial : ℂ) := by
  induction j with
  | zero => simp [h0]
  | succ j ih =>
    have h := hs (2*j)
    rw [show 2 * (j+1) = 2*j+1+1 by omega, ascPochhammer_succ_eval, pow_succ]
    simp only [Nat.factorial_succ, Complex.ofReal_mul, Complex.ofReal_add,
      Complex.ofReal_natCast, Complex.ofReal_div, Complex.ofReal_ofNat, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at h ih ⊢
    linear_combination
      (((j : ℂ)+1) * j.factorial * Complex.ofReal ((ascPochhammer ℝ j).eval (N.val/2 : ℝ)) / 2) * h +
      (((j : ℂ)+1) * (2*j+1) * q / 2) * ih

theorem moment_even (j : ℕ) :
    M (2*j) / ((2*j).factorial : ℂ) =
      (q/4)^j / ((j.factorial : ℂ) * Complex.ofReal ((ascPochhammer ℝ j).eval (N.val/2 : ℝ))) := by
  have hν : 0 < (N.val/2 : ℝ) := half_pos (Nat.cast_pos.mpr N.pos)
  exact (div_eq_div_iff (Nat.cast_ne_zero.mpr (2*j).factorial_ne_zero)
    (mul_ne_zero (Nat.cast_ne_zero.mpr j.factorial_ne_zero)
      (Complex.ofReal_ne_zero.mpr (ascPochhammer_pos j _ hν).ne'))).mpr (moment_cross h0 hs j)

theorem laguerre_term {m j : ℕ} (hj : j ≤ m) :
    (multiplier m (2*j) : ℂ) * M (2*j) / ((2*j).factorial : ℂ) =
      ((laguerre (N.val/2 : ℝ) m).coeff j : ℂ) * (-q / (4 * (m : ℂ)))^j := by
  have he : (damping m j : ℂ) / (j.factorial : ℂ) = (m.choose j : ℂ) / (m : ℂ)^j := by
    simpa only [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_pow] using
      congrArg Complex.ofReal (damping_div_factorial m j)
  rw [mul_div_assoc, moment_even h0 hs, multiplier, show 2*j / 2 = j by omega, coeff_laguerre _ hj]
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_natCast, Complex.ofReal_neg, Complex.ofReal_one]
  have hx : (-1 : ℂ)^j * (-q / (4 * (m : ℂ)))^j = (q/4)^j / (m : ℂ)^j := by
    rw [← mul_pow, neg_one_mul, neg_div, neg_neg, div_mul_eq_div_div, div_pow]
  rw [mul_assoc (_ / _), hx]
  calc
    _ = ((damping m j : ℂ) / (j.factorial : ℂ)) *
        ((q/4)^j / Complex.ofReal ((ascPochhammer ℝ j).eval (N.val/2 : ℝ))) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ac_rfl
    _ = _ := by rw [he, div_mul_div_comm, div_mul_div_comm, mul_comm ((m : ℂ)^j)]

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
