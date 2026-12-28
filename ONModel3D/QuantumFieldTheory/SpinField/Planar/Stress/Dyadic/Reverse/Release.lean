module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Reverse.Energy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Reverse.Iterate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Removing the logarithm cutoff with the surface-energy estimate

For thresholds at most a constant times the surface area, the
truncated threshold still dominates a multiple of the square root.
For larger thresholds the surface comparison gives exponential decay.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse

open Critical NonGaussian Filter MeasureTheory Real
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {β c C H K R a : ℝ} {J : ℕ}

private theorem clipped_power (hK : 1 ≤ K) (hR : 0 ≤ R) (hH : 1 ≤ H)
    (ha : 0 < a) (h : H ≤ 2 * K * R ^ 2) :
    H ^ (a / 2) ≤ (2 * K) ^ (a / 2) * (min R H) ^ a := by
  have hK' := zero_lt_one.trans_le hK
  have hH' := zero_lt_one.trans_le hH
  have hm := le_min hR hH'.le
  have he : H ≤ 2 * K * (min R H) ^ 2 := by
    rcases le_total R H with hh | hh
    · rwa [min_eq_left hh]
    rw [min_eq_right hh]
    exact le_trans (by nlinarith only [hH] : H ≤ H ^ 2)
      (le_mul_of_one_le_left (sq_nonneg H) (by linarith only [hK]))
  refine (Real.rpow_le_rpow hH'.le he (half_pos ha).le).trans_eq ?_
  rw [Real.mul_rpow (by positivity) (sq_nonneg _), ← Real.rpow_natCast_mul hm]
  norm_num
  exact Or.inl (by congr 1; ring)

theorem Truncated.remove (ht : Truncated ν a c C)
    (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < a) (ha' : a ≤ 1)
    (hc : 0 < c) (hC : 0 < C) :
    ∃ b F : ℝ, 0 < b ∧ 0 < F ∧ ReverseMoment ν (a / 2) b F := by
  obtain ⟨K, hK, hsurf⟩ := finite_energy hν
  have hK' := zero_lt_one.trans_le hK
  let u := (2 * K) ^ (a / 2)
  have hu : 0 < u := by unfold u; positivity
  let b := min (1 / 2) (c / u)
  have hb : 0 < b := by unfold b; positivity
  let F := max C (exp b)
  have hF : 0 < F := hC.trans_le (le_max_left _ _)
  refine ⟨b, F, hb, hF, ?_⟩
  filter_upwards [ht, eventually_ge_atTop 1] with r hr hr' f hmeas hs hf H hH hprob
  have htest : Test r f := ⟨hmeas, hs, hf⟩
  change average r f ≤ _
  by_cases h₁ : H < 1
  · refine (htest.average_le_one r).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le)
    rw [← Real.exp_add, Real.one_le_exp_iff]
    exact sub_nonneg.mpr (mul_le_of_le_one_right hb.le
      (Real.rpow_le_one hH h₁.le (half_pos ha).le))
  have h₁' := le_of_not_gt h₁
  rcases le_total H (2 * K * (r : ℝ) ^ 2) with h | h
  · have hl := clipped_power hK (Nat.cast_nonneg _) h₁' ha h
    have hv : b * H ^ (a / 2) ≤ c * (min (r : ℝ) H) ^ a := by
      refine (mul_le_mul_of_nonneg_left hl hb.le).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        ((le_div_iff₀ hu).mp (min_le_right _ _)) (by positivity)
    exact (hr f htest H hH hprob).trans
      (mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr (neg_le_neg hv))
        (exp_pos _).le hF.le)
  · have hv : H ^ (a / 2) ≤ H := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
        h₁' (by linarith only [ha'] : a / 2 ≤ 1)
    have hv' := mul_le_mul (show b ≤ 1 / 2 from min_le_left _ _) hv
      (Real.rpow_nonneg hH _) (by norm_num)
    have hF' : 1 ≤ F := (Real.one_le_exp_iff.mpr hb.le).trans (le_max_right _ _)
    refine (hsurf r hr' f htest H hprob).trans ?_
    refine le_trans ?_ (le_mul_of_one_le_left (exp_pos _).le hF')
    exact Real.exp_le_exp.mpr (by linarith only [h, hv'])

/-- A strict strip gain of `β` yields the logarithmic exponent
`β / (8 * (1 + β))` for arbitrary Borel tests of the inner cube. -/
theorem Step.reverse (h : Step ν β c C J)
    (hν : IsFreeBoundaryState betaChi ν) (hβ : 0 < β) (hc : 0 < c) (hC : 0 < C) :
    ∃ d A : ℝ, 0 < d ∧ 0 < A ∧ ReverseMoment ν (β / (8 * (1 + β))) d A := by
  obtain ⟨b, B, hb, hB, ht⟩ := h.truncate hβ hc hC
  have hp := power_pos hβ
  have he : β / (8 * (1 + β)) = (1 / 4 * power β) / 2 := by
    unfold power
    field_simp
    ring
  rw [he]
  exact ht.remove hν (by positivity) (by linarith only [power_lt_one hβ]) hb hB

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse
end
