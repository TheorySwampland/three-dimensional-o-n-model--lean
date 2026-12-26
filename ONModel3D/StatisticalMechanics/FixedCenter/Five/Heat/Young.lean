module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One-sided Young bounds used in the logarithmic slope estimate.
The gradient of the truncated cost has magnitude at most one at the scales in use.
This permits any retained slope moment between one and two. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat

variable {k u v ℓ R S A : ℝ}

/-- Trade a bounded speed against an `ℓ`-moment of the nonnegative slope. -/
theorem young (hk : 0 < k) (hl : 1 ≤ ℓ) (hl' : ℓ ≤ 2) (hu : 0 ≤ u)
    (hv : 0 ≤ v) (hv' : v ≤ 1) :
    v * u ≤ k * v ^ 2 + k ^ (1 - ℓ) * u ^ ℓ := by
  rcases le_total u (k * v) with h|h
  · apply le_add_of_le_of_nonneg _ (mul_nonneg (Real.rpow_nonneg hk.le _) (Real.rpow_nonneg hu _))
    exact (mul_le_mul_of_nonneg_left h hv).trans_eq (by ring)
  · apply le_add_of_nonneg_of_le (mul_nonneg hk.le (sq_nonneg _))
    have hvp : v ≤ v ^ (ℓ - 1) := by
      rcases hv.eq_or_lt with he|hv0
      · exact he.symm.trans_le (Real.rpow_nonneg hv _)
      exact (Real.rpow_one v).symm.le.trans
        (Real.rpow_le_rpow_of_exponent_ge hv0 hv' (by linarith))
    have h1 := Real.rpow_le_rpow hv ((le_div_iff₀' hk).mpr h) (sub_nonneg.mpr hl)
    refine (mul_le_mul_of_nonneg_right (hvp.trans h1) hu).trans_eq ?_
    rw [Real.div_rpow hu hk.le, div_eq_mul_inv, ← Real.rpow_neg hk.le,
      neg_sub, mul_comm _ (k ^ _), mul_assoc, ← Real.rpow_add_one' hu (by linarith),
      sub_add_cancel]

theorem young_remainder (hk : 0 < k) (hl : 1 ≤ ℓ) (hl' : ℓ ≤ 2) (hu : 0 ≤ u)
    (hr : 0 ≤ R) (hs : S ≤ u + R) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    v * S ≤ k * v ^ 2 + k ^ (1 - ℓ) * u ^ ℓ + R := by
  refine (mul_le_mul_of_nonneg_left hs hv).trans ?_
  rw [mul_add]
  exact add_le_add (young hk hl hl' hu hv hv') (mul_le_of_le_one_left hr hv')

/-- The bounded part of a slope needs only a first-moment estimate. -/
theorem young_bounded (hk : 0 < k) (hl : 1 ≤ ℓ) (hl' : ℓ ≤ 2) (hu : 0 ≤ u)
    (ha : u ≤ A) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    v * u ≤ k * v ^ 2 + k ^ (1 - ℓ) * (A ^ (ℓ - 1) * u) := by
  refine (young hk hl hl' hu hv hv').trans
    (add_le_add_right (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hk.le _)) _)
  have h := mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow hu ha (sub_nonneg.mpr hl)) hu
  rwa [← Real.rpow_add_one' hu (by linarith), sub_add_cancel] at h

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat
end
