module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Growth of the true factors and the error paid by thick terminal rings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Marker

open Filter Finset

open Real

variable {J n : ℕ} {K κ θ c δ η B D : ℝ}

/-- The actual separation error must pay for all the true inner and outer
factors. A cubic thickness already suffices. -/
theorem separate_cost (hn : n ≤ J) (hj : 1 ≤ (J:ℝ)) (hc : 0 ≤ c)
    (hK : 1 ≤ K) (hu : K ≤ exp (κ * J)) (hδ : 0 ≤ δ)
    (hsep : δ ≤ exp (-θ * (J:ℝ)^3)) (hlarge : 2 * κ + c + 1 ≤ θ * J) :
    n * (δ * (K ^ n) ^ 2) ≤ exp (-c * J) := by
  have hnj : (n:ℝ) ≤ J := by exact_mod_cast hn
  have hn' : (n:ℝ) ≤ exp J := hnj.trans
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  have hK' : K ^ n ≤ exp (κ * J) ^ J :=
    (pow_le_pow_right₀ hK hn).trans (pow_le_pow_left₀ (zero_le_one.trans hK) hu J)
  refine le_trans (mul_le_mul hn' (mul_le_mul hsep
    (pow_le_pow_left₀ (pow_nonneg (zero_le_one.trans hK) _) hK' 2)
    (sq_nonneg _) (exp_pos _).le) (mul_nonneg hδ (sq_nonneg _)) (exp_pos _).le) ?_
  rw [← Real.exp_natCast_mul, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
    Real.exp_le_exp]
  have hsq : (J:ℝ) ≤ (J:ℝ)^2 := le_self_pow₀ hj (by decide)
  linarith only [mul_le_mul_of_nonneg_right hlarge (sq_nonneg (J:ℝ)), hsq,
    mul_le_mul_of_nonneg_left hsq hc]

theorem separate_first (hK : 1 ≤ K) (hδ : 0 ≤ δ)
    (hs : n * (δ * (K ^ n) ^ 2) ≤ exp (-c * J)) :
    n * (δ * K ^ n) ≤ exp (-c * J) :=
  le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (le_self_pow₀ (one_le_pow₀ hK) (by decide : 2 ≠ 0)) hδ) (Nat.cast_nonneg _)) hs

/-- The sum over changed legs increases only the exponential base in the
word length. -/
theorem restoration_cost (hB : 1 ≤ B) (hD : 0 ≤ D)
    (hs : n * (δ * K ^ n) ≤ exp (-c * J)) (he : η ≤ D * exp (-c * J)) :
    n * (δ * K ^ n) + n * (η * B ^ n) ≤ (2 * B * (1 + D)) ^ n * exp (-c * J) := by
  by_cases hn : n = 0
  · simp [hn, (Real.exp_pos _).le]
  have hu : (n:ℝ) ≤ (2:ℝ)^n := by exact_mod_cast n.lt_two_pow_self.le
  have hp : 1 ≤ (2:ℝ)^n * B^n := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by norm_num)) (one_le_pow₀ hB)
  have hpow : 1 + D ≤ (1+D)^n := le_self_pow₀ (le_add_of_nonneg_right hD) hn
  have hbn := pow_nonneg (zero_le_one.trans hB) n
  have hs' := hs.trans (le_mul_of_one_le_left (exp_pos _).le hp)
  have he' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he hbn)
    (Nat.cast_nonneg n)
  have hd := mul_le_mul_of_nonneg_right hu
    (mul_nonneg (mul_nonneg hD (exp_pos (-c * J)).le) hbn)
  rw [mul_pow, mul_pow]
  apply le_trans (add_le_add hs' (he'.trans hd))
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpow (zero_le_one.trans hp)) (exp_pos _).le)
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Marker
