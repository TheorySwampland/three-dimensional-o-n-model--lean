module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Zero.Input
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Create.Block

/-! The fourth sum of disjoint row pieces, positive/pinch.md (1). Its fourth
power is bounded by the largest squared Hilbert–Schmidt norm of a piece times
the squared Hilbert–Schmidt norm of the whole matrix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Zero

open Finset Schatten

variable {V W τ : Type} [Fintype V] [Fintype W] [Fintype τ]
  [DecidableEq V] [DecidableEq W] [DecidableEq τ]

omit [Fintype V] [Fintype W] [Fintype τ] [DecidableEq V] [DecidableEq W] in
theorem keep_row (l : V → τ) (t : τ) (M : Matrix V W ℝ) :
    Ladder.Low.keep (fun x _ => l x = t) M = rowPart l t M := by
  ext x y
  by_cases h : l x = t <;> simp [Ladder.Low.keep, rowPart_apply, h]

theorem quad_le_four (l : V → τ) (M : Matrix V W ℝ) :
    Ladder.Low.quad (fun t => norm 4 (Ladder.Low.keep (fun x _ => l x = t) M)) ≤ norm 4 M := by
  simp only [keep_row]
  exact Ladder.Low.quad_le (norm_nonneg _ _) (sum_rowPart_four l M)

theorem quad_le_square (l : V → τ) (M : Matrix V W ℝ) {B u : ℝ} (hB : 0 ≤ B) (hu : 0 ≤ u)
    (hM : norm 2 M ≤ B)
    (h : ∀ t, norm 2 (Ladder.Low.keep (fun x _ => l x = t) M) ≤ B * u^(1/2:ℝ)) :
    Ladder.Low.quad (fun t => norm 4 (Ladder.Low.keep (fun x _ => l x = t) M)) ≤ B * u^(1/4:ℝ) := by
  simp only [keep_row] at h ⊢
  refine Ladder.Low.quad_le (by positivity) ?_
  have hp (t : τ) : norm 4 (rowPart l t M)^4 ≤ (B * u^(1/2:ℝ))^2 * norm 2 (rowPart l t M)^2 := by
    rw [show 4 = 2+2 from rfl,pow_add]
    have h₁ := norm_four_le_two (rowPart l t M)
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _ _) (h₁.trans (h t)) 2)
      (pow_le_pow_left₀ (norm_nonneg _ _) h₁ 2) (sq_nonneg _) (sq_nonneg _)
  refine (sum_le_sum fun t _ => hp t).trans ?_
  rw [← mul_sum, sum_rowPart_two]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _ _) hM 2)
    (sq_nonneg _)).trans_eq ?_
  have h₁ : (u^(1/2:ℝ))^2 = u := by rw [← Real.sqrt_eq_rpow,Real.sq_sqrt hu]
  have h₂ : (u^(1/4:ℝ))^4 = u := by
    rw [← Real.rpow_mul_natCast hu]
    norm_num
  rw [mul_pow, mul_pow, h₁, h₂]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Zero
end
