module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Factor

/-! The response of a table of readings to one more factor, positive/change.md (5): the square
sum of the means with the factor is at most its second moment times the largest singular value
of the matrix of the second moments. The Cauchy inequality for one combination is a premise. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten

open Finset Matrix

variable {X : Type} [Fintype X] [DecidableEq X]

theorem form_le_top (M : Matrix X X ℝ) (w : X → ℝ) : w ⬝ᵥ M *ᵥ w ≤ top M * (w ⬝ᵥ w) := by
  have hM := top_nonneg M
  have h₁ := dot_le_sqrt w (M *ᵥ w)
  have h₂ := mulVec_dot_le M w
  have h₃ : 0 ≤ w ⬝ᵥ w := sum_nonneg fun x _ => mul_self_nonneg _
  have h₄ : √(M *ᵥ w ⬝ᵥ M *ᵥ w) ≤ top M * √(w ⬝ᵥ w) := by
    rw [← Real.sqrt_sq hM,← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt h₂
  calc w ⬝ᵥ M *ᵥ w ≤ √(w ⬝ᵥ w) * (top M * √(w ⬝ᵥ w)) :=
        h₁.trans (mul_le_mul_of_nonneg_left h₄ (Real.sqrt_nonneg _))
    _ = top M * (w ⬝ᵥ w) := by rw [mul_left_comm,Real.mul_self_sqrt h₃]

/-- A table which satisfies the Cauchy inequality against every combination. -/
theorem sum_sq_le_top {M : Matrix X X ℝ} {w : X → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ z : X → ℝ, (z ⬝ᵥ w) ^ 2 ≤ a * (z ⬝ᵥ M *ᵥ z)) : ∑ x, w x ^ 2 ≤ a * top M := by
  have h₁ : ∑ x, w x ^ 2 = w ⬝ᵥ w := sum_congr rfl fun x _ => sq _
  have h₂ : 0 ≤ w ⬝ᵥ w := sum_nonneg fun x _ => mul_self_nonneg _
  rw [h₁]
  rcases h₂.eq_or_lt with h₃ | h₃
  · rw [← h₃]
    exact mul_nonneg ha (top_nonneg M)
  · have h₄ := (h w).trans (mul_le_mul_of_nonneg_left (form_le_top M w) ha)
    rw [sq] at h₄
    nlinarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten
end
