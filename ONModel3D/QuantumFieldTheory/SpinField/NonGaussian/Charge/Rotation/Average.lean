module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Rotation.Covariance
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail.Average

/-! Summing the rotation identities over two arbitrary finite sets.
The sets may overlap and each has its own cardinality in the normalization. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge

open MeasureTheory

variable {β : ℝ} [IsBoundaryPhase β] {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {f : SpinConfiguration 2 → ℝ}

theorem cov_div_right (ν : ProbabilityMeasure (SpinConfiguration 2))
    (f g : SpinConfiguration 2 → ℝ) (a : ℝ) :
    cov ν f (fun σ => g σ / a) = cov ν f g / a := by
  simp only [cov, ← mul_div_assoc, integral_div, sub_div]

theorem cov_sum_right {ι : Type} (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hf : Continuous f) (D : Finset ι) (g : ι → SpinConfiguration 2 → ℝ)
    (hg : ∀ i, Continuous (g i)) :
    cov ν f (fun σ => ∑ i ∈ D, g i σ) = ∑ i ∈ D, cov ν f (g i) := by
  have hi (i) : Integrable (g i) ν.toMeasure :=
    (hg i).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hj (i) : Integrable (fun σ => f σ * g i σ) ν.toMeasure :=
    (hf.mul (hg i)).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [cov, Finset.mul_sum, Finset.sum_sub_distrib]
  rw [integral_finsetSum _ (fun i _ => hj i), integral_finsetSum _ (fun i _ => hi i),
    Finset.mul_sum]

theorem cov_square_average (hν : IsFreeBoundaryState β ν) (R : ℕ) (D : Finset Site) :
    cov ν (square ν R) (average ν R D) =
      (∑ x ∈ D, fusion ν R x) / (4 * scale ν R * D.card) := by
  unfold average
  rw [cov_div_right, cov_sum_right ν (continuous_square ν R) D (fun x σ => q σ x) continuous_q]
  simp only [cov_square_q hν, ← Finset.sum_div, div_div, mul_assoc]

theorem cov_square_average_mul (hν : IsFreeBoundaryState β ν) (R : ℕ)
    (D E : Finset Site) :
    cov ν (square ν R) (fun σ => average ν R D σ * average ν R E σ) =
      (∑ x ∈ D, ∑ y ∈ E, (mixed ν R x y - kernel ν (x-y))) /
        (4 * (scale ν R)^2 * D.card * E.card) := by
  have hc (x y : Site) : Continuous fun σ => q σ x * q σ y :=
    (continuous_q x).mul (continuous_q y)
  have he (x) : cov ν (square ν R) (fun σ => ∑ y ∈ E, q σ x * q σ y) =
      ∑ y ∈ E, (mixed ν R x y - kernel ν (x-y)) / 4 := by
    rw [cov_sum_right ν (continuous_square ν R) E (fun y σ => q σ x * q σ y) (hc x)]
    simp only [cov_square_q_mul hν]
  simp only [average, div_mul_div_comm, Finset.sum_mul_sum]
  rw [cov_div_right, cov_sum_right ν (continuous_square ν R) D
    (fun x σ => ∑ y ∈ E, q σ x * q σ y)
    (fun x => continuous_finsetSum E fun y _ => hc x y)]
  simp only [he, ← Finset.sum_div]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge
end
