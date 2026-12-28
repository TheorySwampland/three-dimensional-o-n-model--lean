module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A one-coordinate Gaussian likelihood ratio and a uniform second-order remainder. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction

open Real

def mask (y : ℝ) : ℝ := exp (1 + |y|)

def logRatio (b y s : ℝ) : ℝ := y * (b*s) - (b*s)^2 / 2

def ratio (b y s : ℝ) : ℝ := exp (logRatio b y s)

theorem mask_ge (y : ℝ) : 1 + |y| ≤ mask y :=
  (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1)).trans (add_one_le_exp _)

theorem one_le_mask (y : ℝ) : 1 ≤ mask y :=
  (le_add_of_nonneg_right (abs_nonneg y)).trans (mask_ge y)

variable {b s : ℝ}

theorem logRatio_le (y : ℝ) (hb : 0 ≤ b) (hb' : b ≤ 1) (hs : |s| ≤ 1) :
    |logRatio b y s| ≤ b * (1 + |y|) := by
  have he : |b*s| ≤ b := by
    rw [abs_mul, abs_of_nonneg hb]
    exact mul_le_of_le_one_right hb hs
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (b*s)^2 / 2)]
  have hp : (b*s)^2 ≤ b^2 := (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) he 2)
  nlinarith only [mul_le_mul_of_nonneg_left he (abs_nonneg y), hp,
    mul_le_of_le_one_right hb hb', hb]

theorem ratio_bound (y : ℝ) (hb : 0 ≤ b) (hb' : b ≤ 1) (hs : |s| ≤ 1) :
    (mask y)⁻¹ ≤ ratio b y s ∧ ratio b y s ≤ mask y := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp ((logRatio_le y hb hb' hs).trans
    (mul_le_of_le_one_left (by positivity) hb'))
  rw [mask, ratio, ← exp_neg]
  exact ⟨exp_le_exp.mpr h₁,exp_le_exp.mpr h₂⟩

private theorem remainder (x : ℝ) :
    |exp x - 1 - x| ≤ 3 * x^2 * exp |x| := by
  have hx : 1 ≤ exp |x| := one_le_exp (abs_nonneg _)
  by_cases h : |x| ≤ 1
  · refine (abs_exp_sub_one_sub_id_le h).trans ?_
    exact (show x^2 ≤ 3*x^2 from by nlinarith only [sq_nonneg x]).trans
      (le_mul_of_one_le_right (by positivity) hx)
  have he : 1 ≤ x^2 := by
    rw [← sq_abs]
    nlinarith only [le_of_not_ge h]
  apply (abs_sub _ _).trans
  apply (add_le_add (abs_sub (exp x) 1) (le_refl |x|)).trans
  rw [abs_of_pos (exp_pos _), abs_one]
  linarith only [exp_le_exp.mpr (le_abs_self x), hx, add_one_le_exp |x|,
    le_mul_of_one_le_left (exp_pos |x|).le he]

theorem ratio_error (y : ℝ) (hb : 0 ≤ b) (hb' : b ≤ 1) (hs : |s| ≤ 1) :
    |ratio b y s - 1 - y*b*s| ≤ 4*b^2 * mask y^3 := by
  have hl := logRatio_le y hb hb' hs
  have he : exp |logRatio b y s| ≤ mask y :=
    exp_le_exp.mpr (hl.trans (mul_le_of_le_one_left (by positivity) hb'))
  have ht : (logRatio b y s)^2 ≤ (b * mask y)^2 := (sq_abs _).symm.le.trans
    (pow_le_pow_left₀ (abs_nonneg _) (hl.trans (mul_le_mul_of_nonneg_left (mask_ge _) hb)) 2)
  have hd : |b*s| ≤ b := by
    rw [abs_mul, abs_of_nonneg hb]
    exact mul_le_of_le_one_right hb hs
  have hf : (b*s)^2 ≤ b^2 :=
    (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) hd 2)
  rw [ratio, show ∀ x : ℝ, x - y*b*s = x - logRatio b y s - (b*s)^2/2
    from fun x => by unfold logRatio; ring]
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg (by positivity : 0 ≤ (b*s)^2/2)]
  have hu := (remainder _).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 3)) he
    (exp_pos _).le (by positivity))
  have hm : 1 ≤ mask y ^ 3 := one_le_pow₀ (one_le_mask y)
  linarith only [hu,hf,sq_nonneg b,le_mul_of_one_le_right (sq_nonneg b) hm]

open Finset

/-- The binomial mass left after cancellation of constant and linear terms. -/
def tailMass : ℝ := ∑ k ∈ range 15, (Nat.choose 16 (k+2) : ℝ)

theorem tailMass_nonneg : 0 ≤ tailMass :=
  sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem power_step {a : ℝ} (ha : 0 < a) (hb : a ≤ 1) (x y : ℝ) :
    |x + y| ^ 16 ≤ |x| ^ 16 + 16 * (x ^ 15 * y) +
      tailMass * a ^ 2 * (|x| ^ 16 + |y| ^ 16 / a ^ 16) := by
  let m := max |x| (|y|/a)
  have hm : 0 ≤ m := (abs_nonneg _).trans (le_max_left ..)
  have hm' : m ^ 16 ≤ |x| ^ 16 + |y| ^ 16 / a ^ 16 := by
    rw [← div_pow]
    unfold m
    rcases le_total |x| (|y|/a) with h|h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (by positivity)
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (by positivity)
  have he (k : ℕ) (hk : k ∈ range 15) :
      y^(k+2) * x^(16-(k+2)) * (Nat.choose 16 (k+2) : ℝ) ≤
        (Nat.choose 16 (k+2) : ℝ) * a^2 * (|x|^16 + |y|^16 / a^16) := by
    have hh := mem_range.mp hk
    have hy : |y| ≤ a*m := (div_le_iff₀' ha).mp (le_max_right ..)
    apply (le_abs_self _).trans
    rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_of_nonneg (Nat.cast_nonneg (Nat.choose 16 (k+2)) : (0 : ℝ) ≤ _ )]
    have hpow := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hy (k+2))
      (pow_le_pow_left₀ (abs_nonneg x) (le_max_left |x| (|y|/a)) (16-(k+2)))
      (by positivity) (by positivity)
    rw [mul_pow, mul_assoc, ← pow_add, show k+2+(16-(k+2)) = 16 by omega] at hpow
    have hv := hpow.trans (mul_le_mul (pow_le_pow_of_le_one ha.le hb (by omega : 2 ≤ k+2))
      hm' (by positivity) (by positivity))
    refine (mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg _)).trans_eq ?_
    ring
  have ht := sum_le_sum he
  rw [← sum_mul, ← sum_mul] at ht
  rw [show |x+y|^16 = (x+y)^16 from Even.pow_abs (show Even (16:ℕ) from ⟨8,rfl⟩) _, show |x|^16 = x^16 from
    Even.pow_abs (show Even (16:ℕ) from ⟨8,rfl⟩) _, add_comm x y, add_pow, sum_range_succ', sum_range_succ']
  norm_num only [Nat.zero_add, Nat.add_zero, Nat.sub_zero, pow_zero, Nat.choose_zero_right,
    Nat.cast_one, one_mul, mul_one, Nat.choose_one_right, Nat.cast_ofNat, pow_one,
    show 16 - 1 = (15:ℕ) by rfl]
  unfold tailMass
  rw [show |x|^16 = x^16 from Even.pow_abs (show Even (16:ℕ) from ⟨8,rfl⟩) _] at ht
  linarith only [ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction
end
