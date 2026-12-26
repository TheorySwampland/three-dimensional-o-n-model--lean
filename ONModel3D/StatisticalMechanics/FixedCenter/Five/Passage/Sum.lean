module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Passage.Fine

/-! Combine the initial and increment experiments at each interpolation time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Passage

open MeasureTheory Finset
open Schedule (noise noise_pos noise_step noise_le_half noise_end level size copies)
variable {C D t b h Y L K M s X W H ε CL : ℝ} {R n J : ℕ} {Z f : ℝ → ℝ}

theorem Response.sum (p : Response C D t b h Y L K M s R n X W H Z f)
    (hC : 0 ≤ C) (hM : 0 ≤ M) (hY : 0 ≤ Y) (hH : 0 ≤ H)
    (hZ : ∀ σ, 0 ≤ Z σ) (hR : 0 < R) (hε : 0 < ε)
    (h₁ : 16*(J+1:ℝ) ≤ √(R:ℝ)) (h₂ : 8*C*(J+1:ℝ) ≤ ε*√(R:ℝ))
    {B : ℝ} (hB : 0 ≤ B) (hfinal : X - f (noise J) ≤ ε/4*M + B) :
    X ≤ ε*M + C*(R * (1+K)^2 * (5*(Y + H + totalLoss J Z))) + 2*B := by
  have hl := totalLoss_nonneg J hZ
  refine telescope (J := J) (f := fun j => f (noise j)) (by positivity) hε hC hM
    (by positivity) hB h₁ h₂ p.nonneg (fun _ => p.pred _ (noise_pos _)) ?_ ?_ hfinal
  · rw [Schedule.noise_zero]
    refine p.start.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left ?_ (by positivity))) hC)
    linarith only [hY,hH,hl]
  intro i hi
  have hx := p.step (noise (i+1)) (noise_pos _) (noise_le_half _)
  rw [noise_step] at hx
  refine hx.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left ?_ (by positivity))) hC)
  linarith only [hY,hH,pair_loss hZ hi]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Passage
end
