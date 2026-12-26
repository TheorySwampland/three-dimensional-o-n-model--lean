module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Elevate.Definition
import Mathlib.Tactic

/-! The inverse cutoff is small enough that contracting a planar
coordinate loses less than half of the central radius increase. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Elevate

open MeasureTheory Finset
open Four.Normal (radial)
open scoped ENNReal

variable {s L : ℝ}

theorem cutoff_pos (hL : 4 ≤ L) : 0 < L := by linarith

theorem inv_cutoff (hL : 4 ≤ L) : 0 < L⁻¹ ∧ L⁻¹ ≤ 1 / 4 := by
  rw [one_div]
  exact ⟨inv_pos.mpr (cutoff_pos hL), inv_anti₀ (by norm_num) hL⟩

theorem lift_range (hL : 4 ≤ L) : 0 < L⁻¹ ^ 6 ∧ L⁻¹ ^ 6 ≤ 1 / 2 := by
  obtain ⟨hx, hx'⟩ := inv_cutoff hL
  exact ⟨pow_pos hx _, (pow_le_pow_left₀ hx.le hx' 6).trans (by norm_num)⟩

theorem lift_floor (hL : 4 ≤ L) : L⁻¹ ^ 4 ≤ Real.sqrt (L⁻¹ ^ 6 / 2) := by
  obtain ⟨hx, hx'⟩ := inv_cutoff hL
  have h2 : L⁻¹ ^ 2 ≤ 1 / 2 := (pow_le_pow_left₀ hx.le hx' 2).trans (by norm_num)
  rw [← sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left h2 (pow_nonneg hx.le 6)]

theorem lift_factor (hL : 4 ≤ L) : 1 - L⁻¹ ^ 6 ≤ Real.sqrt (1 - L⁻¹ ^ 6) := by
  obtain ⟨hu, hu'⟩ := lift_range hL
  have h0 : 0 ≤ 1 - L⁻¹ ^ 6 := by linarith
  rw [← sq_le_sq₀ h0 (Real.sqrt_nonneg _), Real.sq_sqrt h0, sq]
  exact mul_le_of_le_one_left h0 (sub_le_self _ hu.le)

theorem reserve (hL : 4 ≤ L) {R : ℝ} (hR : R ≤ L) :
    R ≤ (1 - L⁻¹ ^ 6) * (R + L⁻¹ / 2) := by
  obtain ⟨hx, hx'⟩ := inv_cutoff hL
  have h5 := pow_le_pow_of_le_one hx.le (by linarith : L⁻¹ ≤ 1) (by decide : 2 ≤ 5)
  have h₁ : L⁻¹ ^ 6 * (R + L⁻¹ / 2) ≤ L⁻¹ ^ 6 * (2 * L) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h₂ : L⁻¹ ^ 6 * (2 * L) = 2 * L⁻¹ ^ 5 := by
    have hp := cutoff_pos hL
    field_simp
  nlinarith only [h₁, h₂, h5, mul_le_mul_of_nonneg_left hx' hx.le]

theorem center_cost (hL : 4 ≤ L) {R : ℝ} (hR : R ≤ L) :
    (R + L⁻¹) ^ 2 ≤ R ^ 2 + 3 := by
  obtain ⟨hx, hx'⟩ := inv_cutoff hL
  have h : R * L⁻¹ ≤ 1 := (mul_le_mul_of_nonneg_right hR hx.le).trans_eq
    (mul_inv_cancel₀ (cutoff_pos hL).ne')
  nlinarith only [h, pow_le_pow_left₀ hx.le hx' 2]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Elevate
end
