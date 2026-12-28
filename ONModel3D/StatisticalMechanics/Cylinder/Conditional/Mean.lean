module

public import ONModel3D.StatisticalMechanics.Cylinder.Conditional.Definition
import Mathlib.Tactic

/-! The conditional expectation as a finite weighted average. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional

open Finset
open FixedCenter.Large.Sign (flip unit)

variable {I : Type} [Fintype I] [DecidableEq I] {N : ℕ+}
    (H : (I → Spin N) → ℝ) (σ : I → Spin N)
    (X Y Z : (I → ℤˣ) → ℝ)


theorem den_pos : 0 < ∑ ε : I → ℤˣ, Real.exp (H (flip 0 ε σ)) :=
  sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty

theorem mean_const (r : ℝ) : mean H σ (fun _ => r) = r := by
  rw [mean, ← mul_sum, mul_div_cancel_right₀ _ (den_pos H σ).ne']

theorem mean_add : mean H σ (fun ε => X ε + Y ε) = mean H σ X + mean H σ Y := by
  simp only [mean, add_mul, sum_add_distrib, add_div]

theorem mean_sub : mean H σ (fun ε => X ε - Y ε) = mean H σ X - mean H σ Y := by
  simp only [mean, sub_mul, sum_sub_distrib, sub_div]

theorem mean_mul (r : ℝ) : mean H σ (fun ε => r * X ε) = r * mean H σ X := by
  simp only [mean, mul_assoc, ← mul_sum, mul_div_assoc]

theorem mean_right (r : ℝ) : mean H σ (fun ε => X ε * r) = mean H σ X * r := by
  simp_rw [mul_comm _ r]
  exact mean_mul H σ X r

theorem mean_div (r : ℝ) : mean H σ (fun ε => X ε / r) = mean H σ X / r := by
  simp_rw [div_eq_mul_inv]
  exact mean_right H σ X r⁻¹

theorem mean_sum {κ : Type*} (s : Finset κ) (f : κ → (I → ℤˣ) → ℝ) :
    mean H σ (fun ε => ∑ i ∈ s, f i ε) = ∑ i ∈ s, mean H σ (f i) := by
  simp only [mean, sum_mul, ← sum_div]
  rw [sum_comm]

theorem mean_abs {X : (I → ℤˣ) → ℝ} {a : ℝ} (h : ∀ ε, |X ε| ≤ a) :
    |mean H σ X| ≤ a := by
  rw [mean, abs_div, abs_of_pos (den_pos H σ), div_le_iff₀ (den_pos H σ), mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ε _ => ?_)
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right (h ε) (Real.exp_pos _).le

theorem expectation_eq (U : (I → Spin N) → ℝ) :
    Sign.expectation H U σ = mean H σ (fun ε => U (flip 0 ε σ)) := by
  rw [Sign.expectation, FixedCenter.Large.Sign.average, FixedCenter.Large.Sign.average,
    mul_div_mul_left _ _ (inv_ne_zero (FixedCenter.Large.Sign.card_pos (I := I)).ne')]
  rfl

theorem mean_flip (δ : I → ℤˣ) :
    mean H (flip 0 δ σ) X = mean H σ (fun ε => X (ε * δ)) := by
  have hδ (ε : I → ℤˣ) : ε * δ * δ = ε := by
    funext i
    rcases Int.units_eq_one_or (δ i) with h | h <;> simp [h]
  simp only [mean, FixedCenter.Large.Sign.flip_flip]
  exact congrArg₂ (· / ·)
    (Fintype.sum_equiv (Equiv.mulRight δ) _ _ fun ε => by simp [hδ])
    (Fintype.sum_equiv (Equiv.mulRight δ) _ _ fun _ => rfl)

theorem continuous_mean {H : (I → Spin N) → ℝ} {G : (I → Spin N) → (I → ℤˣ) → ℝ}
    (hH : Continuous H) (hG : ∀ ε, Continuous fun σ => G σ ε) :
    Continuous fun σ => mean H σ (G σ) := by
  have hc (ε : I → ℤˣ) := (hH.comp (FixedCenter.Large.Sign.continuous_flip (a := 0) ε)).rexp
  exact (continuous_finsetSum _ fun ε _ => (hG ε).mul (hc ε)).div
    (continuous_finsetSum _ fun ε _ => hc ε) fun σ => (den_pos H σ).ne'

omit [Fintype I] [DecidableEq I] in
theorem bit_abs (i : I) (ε : I → ℤˣ) : |bit i ε| = 1 := FixedCenter.Large.Sign.abs_unit _

omit [Fintype I] [DecidableEq I] in
theorem bit_mul (i : I) (ε δ : I → ℤˣ) : bit i (ε * δ) = bit i ε * bit i δ :=
  FixedCenter.Large.Sign.unit_mul _ _

omit [Fintype I] [DecidableEq I] in
theorem bit_sq (i : I) (ε : I → ℤˣ) : bit i ε ^ 2 = 1 := FixedCenter.Large.Sign.unit_sq _

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional
end
