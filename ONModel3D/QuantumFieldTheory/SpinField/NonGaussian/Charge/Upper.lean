module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Association.Free
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Covariance
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Rotation.Center
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail.Uniform

/-! The upper bound (11) of the charge criterion. The magnetic fourth
moment, the harmonic second moments and the truncation use one free law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge

open MeasureTheory Truncation

variable {β : ℝ} [IsBoundaryPhase β] {ν : ProbabilityMeasure (SpinConfiguration 2)} {ε C : ℝ}

/-- At each regular radius the covariance of the product is small when the
overlap is small. The comparison constant is fixed before choosing k. -/
theorem covariance_upper (hν : IsFreeBoundaryState β ν) (he : 0 < ε)
    (hc : 1 ≤ C) (M : ℕ)
    (hcross : ∃ A : ℝ, 0 < A ∧ ∀ {m R : ℕ} {D E : Finset Site},
      Separated ν m R D E → Tail.Across ν D E A) :
    ∃ K : ℝ, 0 < K ∧ ∀ {R : ℕ} {D E : Finset Site},
      Regular (mass ν) ε C R → Separated ν M R D E → ∀ k : ℝ, 0 < k →
      |cov ν (square ν R) (fun σ => average ν R D σ * average ν R E σ)| ≤
        k^2 * (Real.sqrt M / 2 * Real.sqrt (overlap ν R / mass ν R)) + K / k := by
  obtain ⟨B,hB,hbound⟩ := Tail.uniform_second hν he hc M hcross
  refine ⟨53/8 + B + B + B,by positivity,?_⟩
  intro R D E hr hs k hk
  obtain ⟨hl,hr',hm⟩ := hbound hr hs
  have h := covariance_bound (ν := ν) hk (continuous_square ν R)
    (continuous_average ν R D) (continuous_average ν R E) (fun c h₁ =>
      square_average_association hν R D E (tilt (k^2) c) (continuous_tilt _ _)
        (tilt_left (sq_nonneg _) h₁) (tilt_right (sq_nonneg _) h₁))
  exact h.trans (add_le_add
    (mul_le_mul_of_nonneg_left (hs.abs_cov_square_average_add_le hν) (sq_nonneg _))
    (div_le_div_of_nonneg_right (add_le_add (add_le_add
      (add_le_add (centered_square_fourth_le hν R) hm) hl) hr') hk.le))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge
end
