module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.ArmLoss.Free
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Return from dyadic logarithms to the original ratios. Equal endpoints
are covered by the axial upper estimate alone. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.ArmLoss

open Budget MeasureTheory Threshold

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {P : Site → ℝ} {p ε : ℝ}

theorem log_density_scale (hν : IsFreeBoundaryState betaChi ν) (j : ℕ) :
    Real.logb 2 (boxDensity ν (2^j) * (2 : ℝ)^j) =
      dyadicLog (boxSum ν) j - 2 * j := by
  rw [Real.logb_mul (boxDensity_pos hν (by positivity)).ne' (by positivity),
    boxDensity_dyadic, Real.logb_div (boxSum_pos hν _).ne' (by positivity),
    logb_two_pow, logb_two_pow, dyadicLog]
  push_cast
  ring

theorem same_radius_le (hν : IsFreeBoundaryState betaChi ν) (hp : ∀ x, 0 < P x)
    {r : ℕ} (hr : 0 < r) :
    visitRatio ν P r / axialRatio ν P r ≤ Critical.pointDecayConstant := by
  rw [visitRatio, axialRatio, div_div_div_cancel_left₀ _ _ (hp _).ne',
    div_le_iff₀ (boxDensity_pos hν hr), boxDensity, ← mul_div_assoc]
  exact axial_upper hν hr

/-- Formula (1) of `ratio/arm.md` for all dyadic s ≤ R with the terminal
shell increment at least p. The factor in front is independent of s and R. -/
theorem interval_ratio (hν : IsFreeBoundaryState betaChi ν) (hP : ∀ x, 0 < P x)
    (hs : Steps (dyadicLog (boxSum ν)) (visitLog ν P) (axialLog ν P))
    (hp : 0 < p) (he : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ i n : ℕ, i ≤ n → Good (dyadicLog (boxSum ν)) p n →
      visitRatio ν P (2^i) / axialRatio ν P (2^n) ≤
        K * ((2 : ℝ)^n / 2^i)^ε *
          Real.sqrt ((boxDensity ν (2^i) * (2 : ℝ)^i) / (boxDensity ν (2^n) * (2 : ℝ)^n)) := by
  obtain ⟨A, _, hA⟩ := hs.interval (dyadic_bounds (state_of_free hν)).2 hp he
  let K := max ((2 : ℝ)^A) Critical.pointDecayConstant
  have hK : 0 < K := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨K, hK, fun i n hin hn => ?_⟩
  have hd (j : ℕ) : 0 < boxDensity ν (2^j) * (2 : ℝ)^j :=
    mul_pos (boxDensity_pos hν (by positivity)) (by positivity)
  rcases hin.eq_or_lt with rfl | hlt
  · rw [div_self (by positivity : (2 : ℝ)^i ≠ 0), Real.one_rpow, mul_one,
      div_self (hd i).ne', Real.sqrt_one, mul_one]
    exact (same_radius_le hν hP (by positivity)).trans (le_max_right _ _)
  have hv := visitRatio_pos hν hP (by positivity : 0 < (2 : ℕ)^i)
  have ht := axialRatio_pos hν hP (2^n)
  have hr := div_pos (hd i) (hd n)
  have hk := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by positivity : 0 < (2 : ℝ)^A) (show (2 : ℝ)^A ≤ K from le_max_left _ _)
  rw [Real.logb_rpow (by norm_num) (by norm_num)] at hk
  apply (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) (div_pos hv ht)
    (mul_pos (by positivity) (Real.sqrt_pos.mpr hr))).mp
  rw [Real.logb_div hv.ne' ht.ne', ← visitLog_eq, ← axialLog_eq,
    Real.logb_mul (by positivity) (Real.sqrt_pos.mpr hr).ne',
    Real.logb_mul hK.ne' (by positivity), Real.sqrt_eq_rpow,
    Real.logb_rpow_eq_mul_logb_of_pos hr, Real.logb_rpow_eq_mul_logb_of_pos (by positivity),
    Real.logb_div (hd i).ne' (hd n).ne', log_density_scale hν, log_density_scale hν,
    Real.logb_div (by positivity) (by positivity), logb_two_pow, logb_two_pow]
  linarith only [hA i n hlt hn, hk]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.ArmLoss
end
