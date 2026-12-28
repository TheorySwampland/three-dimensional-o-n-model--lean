module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Passing from admissible integer scales to pointwise decay
-/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period.Near

theorem scale (M C : ℝ) (hm : 0 < M) (hc : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ (R : ℕ) (A d B : ℝ), 1 ≤ A → 0 ≤ d →
      d ≤ 16*(R:ℝ) → B ≤ M →
      (∀ s : ℕ, 2 ≤ s → s ≤ R → 16*(s:ℝ) < d → B ≤ C*A^2/(s:ℝ)^4) →
      B ≤ K*A^2/(1+d)^4 := by
  refine ⟨max M C * 65^4, by positivity, ?_⟩
  intro R A d B hA hd hr hb hf
  rw [le_div_iff₀ (by positivity)]
  by_cases h : d < 64
  · have h₁ : 1 + d ≤ 65 := by linarith
    refine (mul_le_mul (hb.trans (le_max_left M C))
      (pow_le_pow_left₀ (by positivity) h₁ 4) (by positivity) (by positivity)).trans ?_
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hA)
  let s := ⌊d/32⌋₊
  have hs₀ : 2 ≤ s := Nat.le_floor (by norm_num; linarith)
  have hs₁ : (s:ℝ) ≤ d/32 := Nat.floor_le (by positivity)
  have hs₂ : d/32 < (s:ℝ) + 1 := Nat.lt_floor_add_one _
  have hsr : s ≤ R := by
    exact_mod_cast (show (s:ℝ) ≤ R by linarith)
  have hp : (2:ℝ) ≤ s := by exact_mod_cast hs₀
  have hp' : 0 < (s:ℝ) := by linarith
  have h₁ : 1 + d ≤ 65 * (s:ℝ) := by linarith
  refine (mul_le_mul (hf s hs₀ hsr (by linarith))
    (pow_le_pow_left₀ (by positivity) h₁ 4) (by positivity) (by positivity)).trans ?_
  rw [mul_comm (65:ℝ),mul_pow,← mul_assoc,div_mul_cancel₀ _ (by positivity)]
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_max_right M C) (by positivity)) (sq_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period.Near
