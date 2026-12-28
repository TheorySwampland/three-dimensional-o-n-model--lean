module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Pole.Angle

/-! If the first harmonic is at most one eighth, the higher harmonics
change the aligned partition sum by at most two sevenths of its mean. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Wire.Pole

variable {P : Circle → ℝ} {M : ℝ}

theorem oscillation (hP : Continuous P) (h0 : mode P 0 = (M:ℂ))
    (h : ∀ n : ℕ, ‖mode P n‖ ≤ M * (1/8:ℝ)^n) (u : Circle) :
    |P u - M| ≤ 2*M/7 := by
  obtain ⟨x,rfl⟩ := phase_surjective u
  have hG := (hasSum_geometric_of_lt_one (show 0 ≤ (1/8:ℝ) by norm_num) (by norm_num)).mul_left M
  have hS : Summable (fourierCoeff (liftAngle hP)) := by
    apply Summable.of_nat_of_neg_add_one
    · exact Summable.of_norm_bounded hG.summable fun n => (liftMode hP n).symm ▸ h n
    · refine Summable.of_norm_bounded ((summable_nat_add_iff 1).mpr hG.summable) fun n => ?_
      rw [← Nat.cast_succ, liftMode_neg, Complex.norm_conj]
      exact h (n+1)
  have hv (k : ℤ) : ‖fourier k x‖ = 1 := Circle.norm_coe _
  have hF := (hasSum_nat_add_iff' 1).mpr
    (has_pointwise_sum_fourier_series_of_summable hS x).nat_add_neg
  have he : fourierCoeff (liftAngle hP) 0 = (M:ℂ) := (liftMode hP 0).trans h0
  simp only [Finset.sum_range_one, Nat.cast_zero, neg_zero, he, fourier_zero,
    smul_eq_mul, mul_one, add_sub_add_right_eq_sub] at hF
  have hH := (hasSum_nat_add_iff' 1).mpr (hG.add hG)
  have ht := hF.norm_le_of_bounded hH fun n => by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, hv, hv, mul_one, mul_one, liftMode, liftMode_neg, Complex.norm_conj]
    exact add_le_add (h (n+1)) (h (n+1))
  rw [Finset.sum_range_one, pow_zero, mul_one] at ht
  change ‖(P _ : ℂ) - (M:ℂ)‖ ≤ _ at ht
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at ht
  exact ht.trans_eq (by ring)

theorem relative (hP : Continuous P) (h0 : mode P 0 = (M:ℂ))
    (h : ∀ n : ℕ, ‖mode P n‖ ≤ M * (1/8:ℝ)^n) (u : Circle) :
    P 1 ≤ 2 * P u := by
  have ha := (abs_le.mp (oscillation hP h0 h 1)).2
  have hb := (abs_le.mp (oscillation hP h0 h u)).1
  have hM := (norm_nonneg _).trans (h 0)
  rw [pow_zero, mul_one] at hM
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Wire.Pole
