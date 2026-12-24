module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail.Product

/-! A single constant at fixed ε, C and volume ratio M, valid for
every regular radius and every separated pair of cubes there. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail

open MeasureTheory

variable {β : ℝ} [IsBoundaryPhase β] {ν : ProbabilityMeasure (SpinConfiguration 2)} {ε C : ℝ}

/-- Uniform version of (8). The supplied reflection estimate is used
only on the pair of cubes at the current radius. -/
theorem uniform_product_le (hν : IsFreeBoundaryState β ν) (he : 0 < ε) (hc : 1 ≤ C)
    (M : ℕ) (hcross : ∃ A : ℝ, 0 < A ∧ ∀ {m R : ℕ} {D E : Finset Site},
      Separated ν m R D E → Across ν D E A) :
    ∃ K : ℝ, 0 < K ∧ ∀ {R : ℕ} {D E : Finset Site},
      Regular (mass ν) ε C R → Separated ν M R D E →
      (∫ σ, (average ν R D σ)^2 * (average ν R E σ)^2 ∂ν.toMeasure) ≤ K := by
  obtain ⟨A, ha, hp⟩ := hcross
  refine ⟨1 + A * (rowConstant ε C * M)^2, by positivity, fun h hd => ?_⟩
  exact (product_le hν he hc h hd ha.le (hp hd)).trans (le_add_of_nonneg_left zero_le_one)

/-- Both single readings and their product have bounded second moment
with the same constant. This is the form for a truncation argument. -/
theorem uniform_second (hν : IsFreeBoundaryState β ν) (he : 0 < ε) (hc : 1 ≤ C)
    (M : ℕ) (hcross : ∃ A : ℝ, 0 < A ∧ ∀ {m R : ℕ} {D E : Finset Site},
      Separated ν m R D E → Across ν D E A) :
    ∃ K : ℝ, 0 < K ∧ ∀ {R : ℕ} {D E : Finset Site},
      Regular (mass ν) ε C R → Separated ν M R D E →
      (∫ σ, (average ν R D σ)^2 ∂ν.toMeasure) ≤ K ∧
      (∫ σ, (average ν R E σ)^2 ∂ν.toMeasure) ≤ K ∧
      (∫ σ, (average ν R D σ * average ν R E σ)^2 ∂ν.toMeasure) ≤ K := by
  obtain ⟨K, hk, hb⟩ := uniform_product_le hν he hc M hcross
  refine ⟨max K M, hk.trans_le (le_max_left _ _), fun h hd => ?_⟩
  obtain ⟨hl, hr⟩ := average_second_pair hν hd
  refine ⟨hl.trans (le_max_right _ _), hr.trans (le_max_right _ _), ?_⟩
  simp only [mul_pow]
  exact (hb h hd).trans (le_max_left _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail
end
