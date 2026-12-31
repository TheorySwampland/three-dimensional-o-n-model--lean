module

public import ONModel3D.StatisticalMechanics.Cylinder.Infrared.Definition
public import ONModel3D.StatisticalMechanics.Cylinder.Infrared.Origin
public import ONModel3D.StatisticalMechanics.Cylinder.Infrared.Spectrum
import Mathlib.Tactic

/-! A common upper bound on the full box of frequencies. Only the constant
mode uses the lower endpoint of the field window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open Filter
open Excess (lower upper)

variable {N L : ℕ+} {β ρ m δ t : ℝ} {r : ℕ} [NeZero r]

theorem scaledSpectrum_nonneg (hρ : 0 ≤ ρ) (i : Fin N) (k : Frequency) :
    0 ≤ scaledSpectrum N L β ρ m r t i k :=
  mul_nonneg (div_nonneg hρ (sq_nonneg _))
    (div_nonneg (spectrum_nonneg _ _ _ _ _ _ _ _ _) (sq_nonneg _))

theorem rough (hN : 2 ≤ N.val) (hβ : 0 < β) (hρ : 0 < ρ) (hm : 0 < m)
    (hδ : 0 < δ) : Rough N β ρ m r δ := by
  let B := ρ / m^2 * ((r : ℝ)^2 * (8 / β))
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨max (1 / m) B, (one_div_pos.mpr hm).trans_le (le_max_left _ _), ?_⟩
  filter_upwards [even, (Excess.upper_far hδ).eventually_ge_atTop 1] with L hL hU t ht i k hk
  rw [abs_of_nonneg (scaledSpectrum_nonneg hρ.le i k)]
  by_cases hz : k = 0
  · subst k
    have hp := Excess.lower_pos δ L
    have h₁ := hp.trans_le ht.1
    have h₂ := one_div_le_one_div_of_le hp ht.1
    rw [Excess.lower_eq, one_div ((upper δ L)⁻¹), inv_inv] at h₂
    rw [show height 0 = 1 by simp [height], one_pow, div_one]
    refine (scaled_origin_le hN hβ.le hρ hm h₁ i).trans ?_
    rw [show 1 / (m * t) = (1 / m) * (1 / t) by ring]
    exact mul_le_mul (le_max_left _ _) h₂ (one_div_pos.mpr h₁).le
      (hB.trans (le_max_right _ _))
  refine (scaled_nonzero_le hβ hρ hL i hk hz).trans ?_
  exact div_le_div_of_nonneg_right
    ((le_mul_of_one_le_right hB hU).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Excess.upper_pos δ L).le)) (sq_nonneg _)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
