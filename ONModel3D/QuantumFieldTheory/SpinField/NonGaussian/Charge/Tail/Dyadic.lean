module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Definition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Halve the integer radius with rounding down. Regularity is invoked
only against the original radius R, including for the final incomplete
shell. There is no regularity assumption at intermediate radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail

def shellConstant (ε C : ℝ) : ℝ := 8 * C / (1 - (1/2 : ℝ)^ε)

def rowConstant (ε C : ℝ) : ℝ := 1 + shellConstant ε C

variable {ε C : ℝ} {R : ℕ} {Y F : ℕ → ℝ}

theorem shellConstant_pos (he : 0 < ε) (hc : 1 ≤ C) : 0 < shellConstant ε C := by
  have hp := zero_lt_one.trans_le hc
  exact div_pos (by positivity)
    (sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) he))

theorem rowConstant_pos (he : 0 < ε) (hc : 1 ≤ C) : 0 < rowConstant ε C :=
  add_pos zero_lt_one (shellConstant_pos he hc)

theorem shellConstant_eq (he : 0 < ε) (C : ℝ) :
    8 * C + shellConstant ε C * (1/2 : ℝ)^ε = shellConstant ε C := by
  have hh : 0 < 1 - (1/2 : ℝ)^ε := sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) he)
  have h : shellConstant ε C * (1 - (1/2 : ℝ)^ε) = 8 * C := div_mul_cancel₀ _ hh.ne'
  linarith only [h]

theorem halved_ratio (he : 0 < ε) (n R : ℕ) :
    (((n / 2 : ℕ) : ℝ) / R)^ε ≤ (1/2 : ℝ)^ε * ((n : ℝ) / R)^ε := by
  rw [← Real.mul_rpow (by norm_num) (by positivity), ← mul_div_assoc]
  refine Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right ?_ (by positivity)) he.le
  have h : 2 * ((n / 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.mul_div_le n 2
  linarith only [h]

/-- F is the running row sum. The term Y R at radius zero covers the
coincident pair, with no evaluation of the regularity inequality at zero. -/
theorem dyadic_sum (he : 0 < ε) (hc : 1 ≤ C) (hY : 0 ≤ Y R) (h : Regular Y ε C R)
    (h₀ : F 0 ≤ Y R) (hd : ∀ n, 0 < n → n ≤ R → F n ≤ 8 * Y n + F (n/2)) :
    F R ≤ rowConstant ε C * Y R := by
  have hK := (shellConstant_pos he hc).le
  have aux (n : ℕ) (hn : n ≤ R) :
      F n ≤ Y R + shellConstant ε C * ((n : ℝ) / R)^ε * Y R := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hp
      · exact h₀.trans (le_add_of_nonneg_right (by positivity))
      have ht := ih (n/2) (by omega) (by omega)
      have hb := mul_le_mul_of_nonneg_left (h n hp hn) (by norm_num : (0:ℝ) ≤ 8)
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (halved_ratio he n R) hK) hY
      refine (hd n hp hn).trans ((add_le_add hb (ht.trans (add_le_add_right hm _))).trans_eq ?_)
      linear_combination ((n : ℝ) / R)^ε * Y R * shellConstant_eq he C
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · exact h₀.trans (by rw [rowConstant, add_mul, one_mul]; exact le_add_of_nonneg_right (by positivity))
  simpa only [div_self (Nat.cast_pos.mpr hR : 0 < (R:ℝ)).ne', Real.one_rpow, mul_one,
    rowConstant, add_mul, one_mul] using aux R le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail
end
