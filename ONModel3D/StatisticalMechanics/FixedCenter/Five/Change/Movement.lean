module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Change.Scale
import Mathlib.Tactic

/-! The derivative scale is paid by the width estimate. Only the inverse
variance term uses the observation-dependent displacement bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Change

open Coordinate (scale)

variable {D C K R t b h σ Y heat move m U : ℝ}

private theorem rate_le (D : ℝ) (hK : 0 ≤ K) :
    4 * D ^ 2 + 4 + 4 * K ^ 2 + 2 * K ≤ (4 * D ^ 2 + 10) * (1 + K) ^ 2 := by
  have h1 : 1 ≤ (1 + K) ^ 2 := by nlinarith
  have h2 : K ^ 2 ≤ (1 + K) ^ 2 := by nlinarith
  have h3 : K ≤ (1 + K) ^ 2 := by nlinarith
  linarith only [h1, h2, h3, mul_le_mul_of_nonneg_left h1 (sq_nonneg D)]

theorem movement_le (D : ℝ) (hC : 0 ≤ C) (hK : 0 ≤ K) (hR : 0 ≤ R) (hY : 0 ≤ Y)
    (hb : 0 < b) (hh : 0 ≤ h) (hhb : h ≤ b) (hσ : 0 < σ)
    (hX : move ≤ C * R * h ^ 2 * Y) (hX' : move ≤ C * R * σ ^ 2 * (Y + heat))
    (hU : R * (1 + K) ^ 2 * Y ≤ U) (hU' : R * (Y + heat) ≤ U) :
    ((4 * D ^ 2 + 4 + 4 * K ^ 2 + 2 * K) * scale b ^ 2 + 2 / σ ^ 2) * move ≤
      ((4 * D ^ 2 + 10) * scaleSq * C + 2 * C) * U := by
  have hS := scaleSq_nonneg
  have ha : scale b ^ 2 * move ≤ scaleSq * C * R * Y := by
    calc
      _ ≤ scale b ^ 2 * (C * R * b ^ 2 * Y) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        exact hX.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hh hhb 2) (by positivity)) hY)
      _ = _ := by rw [← scale_sq_mul hb]; ring
  conv_lhs => rw [add_mul, mul_assoc]
  conv_rhs => rw [add_mul]
  apply add_le_add
  · calc
      _ ≤ (4 * D ^ 2 + 10) * (1 + K) ^ 2 * (scaleSq * C * R * Y) :=
        (mul_le_mul_of_nonneg_left ha (by positivity)).trans
          (mul_le_mul_of_nonneg_right (rate_le D hK) (by positivity))
      _ = (4 * D ^ 2 + 10) * scaleSq * C * (R * (1 + K) ^ 2 * Y) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hU (by positivity)
  · calc
      _ ≤ 2 / σ ^ 2 * (C * R * σ ^ 2 * (Y + heat)) :=
        mul_le_mul_of_nonneg_left hX' (by positivity)
      _ = 2 * C * (R * (Y + heat)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hU' (by positivity)

theorem noise_le {n : ℕ} (hb : 0 < b) (hR : 0 ≤ R) (hm : m ≤ 3 * R)
    (htail : Real.exp (-K) ≤ t) (hY : t * n ≤ Y) (hU : R * Y ≤ U) :
    8 * scale b ^ 2 * b ^ 2 * Real.exp (-K) * (2 * Real.exp (1 / 2) * m * n) ≤
      48 * scaleSq * Real.exp (1 / 2) * U := by
  have hS := scaleSq_nonneg
  have ht := (mul_le_mul_of_nonneg_right htail (Nat.cast_nonneg n)).trans hY
  have h1 : m * (Real.exp (-K) * n) ≤ 3 * R * Y :=
    mul_le_mul hm ht (by positivity) (by positivity)
  calc
    _ = 16 * scaleSq * Real.exp (1 / 2) * (m * (Real.exp (-K) * n)) := by
      rw [← scale_sq_mul hb]
      ring
    _ ≤ 16 * scaleSq * Real.exp (1 / 2) * (3 * R * Y) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 48 * scaleSq * Real.exp (1 / 2) * (R * Y) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hU (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Change
end
