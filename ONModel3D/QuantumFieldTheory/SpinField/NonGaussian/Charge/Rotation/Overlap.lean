module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Rotation.Average

/-! The linear covariance in the truncation argument costs the square
root of the overlap divided by the charge-two mass. Only the volume
fractions and containment in the magnetic box are needed here. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge

open MeasureTheory

variable {β : ℝ} [IsBoundaryPhase β] {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {R M : ℕ} {D E : Finset Site}

theorem overlap_nonneg (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ) :
    0 ≤ overlap ν R :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem sum_fusion_sq_le (ν : ProbabilityMeasure (SpinConfiguration 2)) (hD : D ⊆ box R) :
    (∑ x ∈ D, fusion ν R x)^2 ≤ (D.card : ℝ) * overlap ν R := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq D (fun _ => (1 : ℝ)) (fusion ν R)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg hD fun _ _ _ => sq_nonneg _) (Nat.cast_nonneg _))

theorem abs_cov_square_average_le (hν : IsFreeBoundaryState β ν)
    (hD : D ⊆ box R) (hcard : (box R).card ≤ M * D.card) :
    |cov ν (square ν R) (average ν R D)| ≤
      Real.sqrt M / 4 * Real.sqrt (overlap ν R / mass ν R) := by
  have hv : 0 < ((box R).card : ℝ) := Nat.cast_pos.mpr (card_box_pos R)
  have hvol : ((box R).card : ℝ) ≤ (M : ℝ) * D.card := by exact_mod_cast hcard
  have hd : 0 < (D.card : ℝ) :=
    pos_of_mul_pos_right (hv.trans_le hvol) (Nat.cast_nonneg _)
  have hy := mass_pos hν R
  have hp := overlap_nonneg ν R
  rw [cov_square_average hν]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, div_pow, mul_pow (Real.sqrt M / 4), div_pow,
    Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (div_nonneg hp hy.le)]
  calc
    _ ≤ (D.card : ℝ) * overlap ν R / (4 * scale ν R * D.card)^2 :=
      div_le_div_of_nonneg_right (sum_fusion_sq_le ν hD) (sq_nonneg _)
    _ = (box R).card * overlap ν R / (16 * mass ν R * D.card) := by
      rw [mul_pow, mul_pow, scale_sq hν]
      field_simp
      ring
    _ ≤ ((M : ℝ) * D.card) * overlap ν R / (16 * mass ν R * D.card) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hvol hp) (by positivity)
    _ = _ := by field_simp; ring

theorem cov_add_right (ν : ProbabilityMeasure (SpinConfiguration 2))
    {f g h : SpinConfiguration 2 → ℝ} (hf : Continuous f)
    (hg : Continuous g) (hh : Continuous h) :
    cov ν f (fun σ => g σ + h σ) = cov ν f g + cov ν f h := by
  simp only [cov, mul_add]
  rw [integral_add (by exact (hf.mul hg).integrable_of_hasCompactSupport (.of_compactSpace _))
    (by exact (hf.mul hh).integrable_of_hasCompactSupport (.of_compactSpace _)),
    integral_add (hg.integrable_of_hasCompactSupport (.of_compactSpace _))
      (hh.integrable_of_hasCompactSupport (.of_compactSpace _))]
  ring

theorem Separated.abs_cov_square_average_add_le (h : Separated ν M R D E)
    (hν : IsFreeBoundaryState β ν) :
    |cov ν (square ν R) (fun σ => average ν R D σ + average ν R E σ)| ≤
      Real.sqrt M / 2 * Real.sqrt (overlap ν R / mass ν R) := by
  rw [cov_add_right ν (continuous_square ν R) (continuous_average ν R D)
    (continuous_average ν R E)]
  exact (abs_add_le _ _).trans ((add_le_add (abs_cov_square_average_le hν h.left h.card_left)
    (abs_cov_square_average_le hν h.right h.card_right)).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge
end
