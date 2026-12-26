module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Passage.Last

/-! The last prediction is within a small fraction of the angular pressure and an integrable loss. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Passage

open MeasureTheory Finset
open Schedule (noise noise_pos noise_step noise_le_half noise_end level size copies)
variable {C D t b h Y L K M s X W H ε CL : ℝ} {R n J : ℕ} {Z f : ℝ → ℝ}

theorem Response.extra (p : Response C D t b h Y L K M s R n X W H Z f)
    (hD : 0 ≤ D) (ht : 0 < t) (ht' : t ≤ 1) (hs : s ∈ Set.Ioo (0:ℝ) 1)
    (hY : t*n ≤ Y) (hK : 0 ≤ K) (he : Real.exp (-K) ≤ t) (hL : L ≤ CL*(1+K)) :
    W + L*Y + Real.exp (Angular.price D 3)*n*Real.exp (-K) ≤ M + surcharge D CL * (1+K)*Y := by
  have hy := (mul_nonneg ht.le (Nat.cast_nonneg (α := ℝ) n)).trans hY
  have ha := p.price_le hD ht ht' hs hY
  have hh := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) n)).trans hY)
    (Real.exp_pos (Angular.price D 3)).le
  unfold surcharge
  linarith only [ha,hh,mul_le_mul_of_nonneg_right hL hy,
    show 0 ≤ (D + 2 + Real.exp (Angular.price D 3))*K*Y by positivity]

theorem Response.last (p : Response C D t b h Y L K M s R n X W H Z f)
    (hD : 0 ≤ D) (ht : 0 < t) (ht' : t ≤ 1) (hs : s ∈ Set.Ioo (0:ℝ) 1)
    (hY : t*n ≤ Y) (hK : 0 ≤ K) (he : Real.exp (-K) ≤ t) (hL : L ≤ CL*(1+K))
    (hCL : 1 ≤ CL) (hh : 0 < h) (hb : t ≤ b) (h' : h ≤ b) (hM : 0 ≤ M)
    (hε : 4*h/b ≤ ε/4) (hZ : ∀ σ, 0 ≤ Z σ) (hJ : noise J ≤ t^2) :
    X - f (noise J) ≤ ε/4*M + (1+4*surcharge D CL)*(1+K)*(Y+totalLoss J Z) := by
  have hbp := ht.trans_le hb
  have hy := (mul_nonneg ht.le (Nat.cast_nonneg (α := ℝ) n)).trans hY
  have hl := totalLoss_nonneg J hZ
  have ht₁ := fine_loss hbp hb ht ht' hK hY hJ hl (final_loss hZ)
  have h₂ := mul_le_mul_of_nonneg_left (p.extra hD ht ht' hs hY hK he hL)
    (by positivity : 0 ≤ 4*h/b)
  have h₃ : 4*h/b ≤ 4 := (div_le_iff₀ hbp).mpr (by linarith only [h'])
  have hc := surcharge_pos hD hCL
  refine (p.fine _ _ (noise_pos J) (noise_pos J)).trans ?_
  linarith only [ht₁,h₂,mul_le_mul_of_nonneg_right hε hM,
    mul_le_mul_of_nonneg_right h₃ (show 0 ≤ surcharge D CL*(1+K)*Y by positivity),
    show 0 ≤ surcharge D CL*(1+K)*totalLoss J Z by positivity,hy,hl]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Passage
end
