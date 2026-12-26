module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Bound
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Sixth coefficient of an even limit of normalized real-rooted polynomials.
The paired-root bound applied to the sixth reciprocal power sum gives the
Gaussian upper bound for the corresponding exponential moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Mark

open QuantumFieldTheory.SpinField.NonGaussian.LeeYang

variable {c : ℕ → ℝ}

theorem fourth_le (hc : c ∈ splitClosure) : powerSum c 3 ≤ (powerSum c 1) ^ 2 := by
  refine closure_minimal ?_ (isClosed_le (continuous_powerSum 3) ((continuous_powerSum 1).pow 2)) hc
  rintro _ ⟨p,hp,h0,rfl⟩
  obtain ⟨d,r,hr⟩ := powerSum_of_splits hp h0
  change powerSum p.coeff 3 ≤ powerSum p.coeff 1 ^ 2
  rw [hr, hr, sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [show (r i)^(3+1) = (r i)^2 * (r i)^2 by ring]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun i => r i ^ 2)
    (fun j _ => sq_nonneg _) hi) (sq_nonneg _)

theorem sixth_le (hc : c ∈ splitClosure) (ho : ∀ k, c (2*k+1) = 0) :
    powerSum c 5 ≤ powerSum c 3 * (3/4 * powerSum c 1) := by
  have h : 0 ≤ powerSum c 1 := powerSum_nonneg hc 0
  have he := powerSum_le hc (powerSum_even ho 2) 1
  rw [pow_one] at he
  refine he.trans (mul_le_mul_of_nonneg_left ?_ (powerSum_nonneg hc 1))
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  linarith only [fourth_le hc, sq_nonneg (powerSum c 1)]

/-- In characteristic-function coefficients the signs of orders two and six
are both negative. -/
theorem coefficient_bound (hc : c ∈ splitClosure) (ho : ∀ k, c (2*k+1) = 0) :
    c 2 ^ 3 ≤ 6 * c 6 := by
  have he := powerSum_even ho
  have h0 : powerSum c 0 = 0 := he 0
  have h2 : powerSum c 2 = 0 := he 1
  have h4 : powerSum c 4 = 0 := he 2
  have h1 : powerSum c 1 = -2 * c 2 := by
    rw [powerSum_eq, Finset.sum_range_one, h0]
    norm_num
    ring
  have h3 : powerSum c 3 = 2 * c 2 ^ 2 - 4 * c 4 := by
    rw [powerSum_eq]
    norm_num [Finset.sum_range_succ, h0, h1, h2]
    ring
  have h5 : powerSum c 5 = -(2 * c 2 ^ 3) + 6 * c 2 * c 4 - 6 * c 6 := by
    rw [powerSum_eq]
    norm_num [Finset.sum_range_succ, h0, h1, h2, h3, h4]
    ring
  have h := sixth_le hc ho
  rw [h1, h3, h5] at h
  linarith only [h]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Mark
end
