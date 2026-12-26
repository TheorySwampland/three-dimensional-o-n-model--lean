module

public import ONModel3D.StatisticalMechanics.Cylinder.AngularLimit.Normalization
public import ONModel3D.StatisticalMechanics.Cylinder.Angular.Result
import Mathlib.Tactic

/-! The lower bound for the angular test controls the mean-square cost of discarding all but the direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.AngularLimit

open Direction MeasureTheory Filter
open Cylinder.Frame (normal)
open scoped Topology ENNReal InnerProductSpace

variable {N L : ℕ+} {β ρ μ ε : ℝ} {R : ℕ}

theorem allowance_sq (N : ℕ+) (hR : 0 < R) :
    allowance N R ^ 2 = 2 * (1 - floor N R) :=
  Real.sq_sqrt (mul_nonneg zero_le_two (sub_nonneg.mpr (floor_le N hR)))

theorem allowance_nonneg (N : ℕ+) (R : ℕ) : 0 ≤ allowance N R := Real.sqrt_nonneg _

theorem lower (hβ : 0 ≤ β) (hρ : 0 < ρ) (hμ : 0 < μ)
    (hi : Angular.Input N β ρ μ) (hA : Shape.Asymptotic N β ρ) (hR : 0 < R) (he : 0 < ε) :
    ∀ᶠ L in Shape.widths, floor N R - ε ≤
      Angular.test N L β ρ R / denominator N L β ρ R := by
  have hu : (floor N R - ε) * factor N R < (2 : ℝ) ^ (-Shape.d N) := by
    refine (mul_lt_mul_of_pos_right (sub_lt_self (floor N R) he) (factor_pos N R)).trans_eq ?_
    exact mul_div_cancel₀ _ (floor_pos N R).ne'
  obtain ⟨t, ht, ht'⟩ := exists_between hu
  have hn := (denominator_limit hρ hA hR).const_mul (floor N R - ε)
  filter_upwards [Shape.even, hn.eventually_lt_const ht, Angular.bound hβ hρ hμ hi hR
    (sub_pos.mpr ht')] with L hL h₁ h₂
  rw [le_div_iff₀ (denominator_pos N hβ ρ hR hL)]
  exact h₁.le.trans (by rwa [sub_sub_cancel] at h₂)

theorem bound (hN : 2 ≤ N.val) (hβ : 0 ≤ β) (hρ : 0 < ρ) (hμ : 0 < μ)
    (hi : Angular.Input N β ρ μ) (hA : Shape.Asymptotic N β ρ) (hR : 0 < R) (he : 0 < ε) :
    ∀ᶠ L in Shape.widths, ‖Affinity.vector N L β R - vector N L β ρ R‖ ≤ allowance N R + ε := by
  have ha := allowance_nonneg N R
  filter_upwards [Shape.even, lower hβ hρ hμ hi hA hR
    (by positivity : 0 < ε ^ 2 / 2)] with L hL hlow
  apply (sq_le_sq₀ (norm_nonneg _) (add_nonneg ha he.le)).mp
  rw [distance_sq hN hβ ρ hR hL, add_sq, allowance_sq N hR]
  linarith [mul_nonneg ha he.le]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.AngularLimit
end
