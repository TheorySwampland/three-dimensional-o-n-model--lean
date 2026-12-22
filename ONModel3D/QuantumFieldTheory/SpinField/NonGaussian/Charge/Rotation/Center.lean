module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Rotation.Covariance
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Pairing.Limit
import ONModel3D.QuantumFieldTheory.SpinField.Critical.AxisWick

/-! Uniform fourth moment of the centered magnetic square. The axial
Wick bound is applied directly to the normalized real reading. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge

open Critical MeasureTheory

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem weight_pos (hν : IsFreeBoundaryState betaChi ν) (R : ℕ) : 0 < weight ν R :=
  inv_pos.mpr (Real.sqrt_pos.mpr (variance_pos hν R))

theorem square_eq_weightedSpin (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ)
    (σ : SpinConfiguration 2) :
    square ν R σ = (weightedSpin (box R) (fun _ => weight ν R) σ 0)^2 := by
  rw [square_eq, weightedSpin_apply, ← Finset.mul_sum, mul_pow]
  rfl

theorem integral_square_pow_le (hν : IsFreeBoundaryState betaChi ν) (R k : ℕ) :
    (∫ σ, (square ν R σ)^k ∂ν.toMeasure) ≤
      ((2*k).factorial : ℝ) / (2^k * k.factorial) * (1/2)^k := by
  have hw := (Pairing.opposite_of_free hν).wick (Mesh.input_of_free hν).symmetric
    (by decide) (box R) (fun _ => weight ν R) (fun _ _ => (weight_pos hν R).le) k
  rw [← integral_square hν R]
  simp only [square_eq_weightedSpin, ← pow_mul]
  exact hw

theorem integral_square_fourth_le (hν : IsFreeBoundaryState betaChi ν) (R : ℕ) :
    (∫ σ, (square ν R σ)^4 ∂ν.toMeasure) ≤ 105 / 16 := by
  exact (integral_square_pow_le hν R 4).trans_eq (by norm_num [Nat.factorial])

private theorem fourth_sub_half {x : ℝ} (hx : 0 ≤ x) :
    (x - 1/2)^4 ≤ x^4 + (1/2)^4 := by
  rcases le_total (1/2) x with h | h
  · exact (pow_le_pow_left₀ (sub_nonneg.mpr h) (sub_le_self _ (by norm_num)) _).trans
      (le_add_of_nonneg_right (by norm_num))
  · rw [← neg_sub, Even.neg_pow (by decide : Even 4)]
    exact (pow_le_pow_left₀ (sub_nonneg.mpr h) (sub_le_self _ hx) _).trans
      (le_add_of_nonneg_left (by positivity))

theorem centered_square_fourth_le (hν : IsFreeBoundaryState betaChi ν) (R : ℕ) :
    (∫ σ, (square ν R σ - (∫ ω, square ν R ω ∂ν.toMeasure))^4 ∂ν.toMeasure) ≤ 53 / 8 := by
  have hc := continuous_square ν R
  have hi : Integrable (fun σ => (square ν R σ)^4) ν.toMeasure :=
    (hc.pow 4).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hj : Integrable (fun σ => (square ν R σ - 1/2)^4) ν.toMeasure :=
    ((hc.sub continuous_const).pow 4).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [integral_square hν R]
  calc
    _ ≤ ∫ σ, (square ν R σ)^4 + (1/2)^4 ∂ν.toMeasure :=
      integral_mono hj (hi.add (integrable_const _)) fun σ => fourth_sub_half (sq_nonneg _)
    _ = (∫ σ, (square ν R σ)^4 ∂ν.toMeasure) + (1/2)^4 := by
      rw [integral_add hi (integrable_const _), integral_const, probReal_univ, one_smul]
    _ ≤ _ := by linarith only [integral_square_fourth_le hν R]

theorem exists_centered_square_fourth_bound (hν : IsFreeBoundaryState betaChi ν) :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℕ,
      (∫ σ, (square ν R σ - (∫ ω, square ν R ω ∂ν.toMeasure))^4 ∂ν.toMeasure) ≤ K :=
  ⟨53 / 8, by norm_num, centered_square_fourth_le hν⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge
end
