module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The two real-number steps of tensor/endpoint.md. The average `X` over many scales is
close to the total weight `S` by the Cauchy inequality and the inequality of
tensor/star.md, and then the mark at a fixed displacement has value at most one. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

/-- The first step: the average over the scales is near its total weight. -/
theorem average_near {S X Y σ : ℝ} (h1 : X ^ 2 ≤ Y + σ) (h2 : S ^ 2 - 2 * S * X + Y ≤ σ) :
    |X - S| ≤ √(2 * σ) := by
  refine Real.abs_le_sqrt ?_
  nlinarith

/-- The second step: `A` is the value at the fixed displacement, `Z` the average of the
three-point values with one leg at this displacement. -/
theorem value_le {S X Y Z A C σ l : ℝ} (hS : 0 ≤ S) (hS' : S ≤ 1) (hl : 0 < l) (hl' : l ≤ 1)
    (hA : |A| ≤ C) (h1 : X ^ 2 ≤ Y + σ) (h2 : S ^ 2 - 2 * S * X + Y ≤ σ)
    (h3 : A ^ 2 ≤ Z + σ)
    (h4 : (S + l) ^ 2 - 2 * (S + l) * (X + l * A) + Y + 2 * l * Z ≤ σ) :
    A ≤ 1 + (C * l + (σ + 3 * √(2 * σ)) / l + σ) := by
  have hσ : 0 ≤ σ := by nlinarith [sq_nonneg (X - S)]
  have hC : 0 ≤ C := (abs_nonneg _).trans hA
  obtain ⟨h5,h6⟩ := abs_le.mp (average_near h1 h2)
  have hA' := (abs_le.mp hA).2
  set τ := √(2 * σ)
  have hτ : 0 ≤ τ := Real.sqrt_nonneg _
  rcases le_or_gt A 1 with h | h
  · have : 0 ≤ C * l + (σ + 3 * τ) / l + σ := by positivity
    linarith
  have h7 : S ^ 2 - 2 * S * τ ≤ Y + σ := by nlinarith [sq_nonneg (X - S)]
  have h8 : 2 * l * Z ≤ 2 * σ + 2 * (2 * S + l) * τ + 2 * (S + l) * l * A := by
    nlinarith [mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ 2 * (S + l)),sq_nonneg l]
  have h9 : 2 * (2 * S + l) * τ ≤ 6 * τ := by nlinarith
  have h10 : 2 * (S + l) * l * A ≤ 2 * l * (A + C * l) := by
    have h11 : S * A ≤ A := mul_le_of_le_one_left (by linarith) hS'
    have h12 : l * A ≤ C * l := by nlinarith
    nlinarith
  have h11 : Z ≤ (σ + 3 * τ) / l + (A + C * l) := by
    rw [← sub_le_iff_le_add,le_div_iff₀ hl]
    nlinarith
  nlinarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
