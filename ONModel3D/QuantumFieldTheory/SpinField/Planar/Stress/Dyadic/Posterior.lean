module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Cumulant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Signal

/-! Gaussian posterior estimates for local stress measurements. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open MeasureTheory

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]

variable {ν : ProbabilityMeasure Ω} {c B : ℝ} {S : I → Ω → ℝ} {X : Ω → ℝ}

/-- The cost depends only on the degree and the prior bounds. This
estimate applies separately to each signal or scaled velocity. -/
theorem Controlled.posterior_le (hx : Controlled ν c B X)
    (hc : 0 < c) (hB : 1 ≤ B) (hS : ∀ i, Controlled ν c B (S i)) (y : I → ℝ) (d : ℕ) :
    posterior ν S y (fun ω => |X ω| ^ d) ≤
      momentCost c B d * Real.sqrt (size y) ^ d :=
  (hx.bound hc hB hS y d).posterior_le (fun i => (hS i).measurable)

theorem Controlled.posterior_le_polynomial (hx : Controlled ν c B X)
    (hc : 0 < c) (hB : 1 ≤ B) (hS : ∀ i, Controlled ν c B (S i)) (y : I → ℝ) (d : ℕ) :
    posterior ν S y (fun ω => |X ω| ^ d) ≤
      momentCost c B d * (1 + (∑ i, (y i)^2) + Fintype.card I) ^ d := by
  have hl : Real.sqrt (size y) ≤ size y := Real.sqrt_le_iff.mpr
    ⟨(size_pos y).le, by rw [pow_two]; exact le_mul_of_one_le_right (size_pos y).le (one_le_size y)⟩
  exact (hx.posterior_le hc hB hS y d).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) hl d) (momentCost_pos hc hB d).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
