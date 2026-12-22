module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Moment
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Single-window cumulants

Take the formal logarithmic derivative of the exponential generating
series of the raw moments. Formula (1) of os/gaussian.md then follows
from the paired-root estimate. This argument uses neither a factorization
of the limiting entire function nor a bound on its exponential type.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang

/-- Cumulants of a normalized sequence of raw moments. Order zero is
zero since the series has constant term one. -/
def cumulant (m : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => -(n.factorial : ℝ) * powerSum (momentCoeff m) n

namespace HasSplitApproximation

variable {m : ℕ → ℝ}

theorem powerSum_odd_order (hm : HasSplitApproximation m) (k : ℕ) :
    powerSum (momentCoeff m) (2*k) = 0 :=
  powerSum_even (fun j => by rw [momentCoeff, hm.odd, zero_div]) k

theorem cumulant_odd (hm : HasSplitApproximation m) (k : ℕ) : cumulant m (2*k+1) = 0 := by
  rw [cumulant, hm.powerSum_odd_order, mul_zero]

theorem powerSum_one (hm : HasSplitApproximation m) :
    powerSum (momentCoeff m) 1 = -m 2 := by
  rw [powerSum_eq, Finset.sum_range_one, hm.powerSum_odd_order 0]
  norm_num [momentCoeff, Nat.factorial]

theorem cumulant_four (hm : HasSplitApproximation m) :
    cumulant m 4 = m 4 - 3 * m 2 ^ 2 := by
  rw [cumulant, powerSum_eq]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hm.powerSum_odd_order 0,
    hm.powerSum_odd_order 1, hm.powerSum_one]
  norm_num [momentCoeff, Nat.factorial]
  ring

theorem powerSum_three (hm : HasSplitApproximation m) :
    powerSum (charCoeff m) 3 = -cumulant m 4 / 6 := by
  have he := hm.rotate 3
  rw [show 3+1 = 4 by rfl, Even.neg_pow (by decide : Even 4), Complex.I_pow_four, one_mul,
    Complex.ofReal_inj] at he
  rw [he, cumulant]
  norm_num [Nat.factorial]

theorem cumulant_four_nonpos (hm : HasSplitApproximation m) : cumulant m 4 ≤ 0 := by
  have hp : 0 ≤ powerSum (charCoeff m) 3 := powerSum_nonneg hm.coeff 1
  rw [hm.powerSum_three] at hp
  linarith

/-- The quantitative Lee–Yang estimate, including the constant 12
for the fourth cumulant. -/
theorem cumulant_bound (hm : HasSplitApproximation m) {k : ℕ} (hk : 2 ≤ k) :
    |cumulant m (2*k)| ≤ ((2*k).factorial : ℝ) / k *
      (-cumulant m 4 / 12) ^ ((k : ℝ) / 2) := by
  obtain ⟨j,rfl⟩ : ∃ j, k = j+2 := ⟨k-2,by omega⟩
  have h5 : powerSum (charCoeff m) 4 = 0 := powerSum_even (charCoeff_odd m) 2
  have hn : 0 ≤ powerSum (charCoeff m) (2*j+3) := by
    rw [show 2*j+3 = 2*(j+1)+1 by omega]
    exact powerSum_nonneg hm.coeff _
  have h4 : 0 ≤ -cumulant m 4 / 12 := div_nonneg (neg_nonneg.mpr hm.cumulant_four_nonpos)
    (by norm_num)
  rw [show 2*(j+2) = (2*j+3)+1 by omega, cumulant, abs_mul, abs_neg, abs_of_nonneg
    (Nat.cast_nonneg _), hm.abs_powerSum, abs_of_nonneg hn]
  refine (mul_le_mul_of_nonneg_left (powerSum_le hm.coeff h5 j) (Nat.cast_nonneg _)).trans_eq ?_
  rw [hm.powerSum_three, show -cumulant m 4 / 6 / 2 = -cumulant m 4 / 12 by ring,
    Real.rpow_div_two_eq_sqrt _ h4, Real.rpow_natCast, pow_add, Real.sq_sqrt h4,
    Nat.factorial_succ (2*j+3)]
  push_cast
  field_simp
  ring

/-- Once the fourth cumulant vanishes, all cumulants above the
variance vanish, with no lower bound on that variance. -/
theorem cumulant_zero (hm : HasSplitApproximation m) (h4 : cumulant m 4 = 0)
    {n : ℕ} (hn : 3 ≤ n) : cumulant m n = 0 := by
  rcases Nat.even_or_odd n with ⟨k,hk⟩ | ⟨k,hk⟩
  · have hk' : 2 ≤ k := by omega
    have h := hm.cumulant_bound hk'
    have hp : 0 < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [h4, neg_zero, zero_div, Real.zero_rpow (half_pos hp).ne', mul_zero] at h
    rw [show n = 2*k by omega]
    exact abs_nonpos_iff.mp h
  · rw [hk, hm.cumulant_odd]

end HasSplitApproximation
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang
end
