module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Live.Step.Tail
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Pinch.Charge

/-! The static charge before and after a step. The perturbation is bounded
uniformly in the phase, so the number of phases does not enter this bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low

open Matrix Finset Schatten Endpoint

variable {V : Type} [Fintype V] [DecidableEq V] {K m t : ℕ} {F : Flow V K}
  {site : Fin K → V} {γ : Fin K → ℝ} {s : V → ℕ} {start : V → Fin m → ℕ}

variable {α : Type} [Fintype α] [DecidableEq α] {b : ℝ}
  {step : V × Fin m ≃ Fin K}

theorem phase_step (A B : Fin m → Matrix V V ℝ) (f : V → α)
    (hb : 0 ≤ b) (hA : phaseCharge A f ≤ b) (hB : ∀ u, norm 4 (B u - A u) ≤ b) :
    phaseCharge B f ≤ 3*b := by
  have h₁ : ∀ u, quad (fun t => norm 4 (rowPart f t (B u))) ≤
      quad (fun t => norm 4 (rowPart f t (A u))) + b := by
    intro u
    let X (t : α) := norm 4 (rowPart f t (A u))
    let Y (t : α) := norm 4 (rowPart f t (B u - A u))
    have hstep (t : α) : norm 4 (rowPart f t (B u)) ≤ X t + Y t := by
      refine le_trans (le_of_eq ?_) (Schatten.norm_add_le (by norm_num : (1:ℝ) < 4)
        (rowPart f t (A u)) (rowPart f t (B u - A u)))
      refine congrArg (norm 4) (Matrix.ext fun x y => ?_)
      by_cases hx : f x = t <;> simp [rowPart_apply,hx]
    have hY : quad Y ≤ b := quad_le hb ((sum_rowPart_four f _).trans
      (pow_le_pow_left₀ (norm_nonneg _ _) (hB u) 4))
    exact (quad_mono (fun _ => norm_nonneg _ _) hstep).trans
      ((quad_add_le X Y).trans (add_le_add le_rfl hY))
  let X (u : Fin m) := quad fun t => norm 4 (rowPart f t (A u))
  let Y (u : Fin m) := quad fun t => norm 4 (rowPart f t (B u))
  have h₂ (u : Fin m) : Y u ^ 4 ≤ 16 * (X u ^ 4 + b ^ 4) := by
    have hu := pow_le_pow_left₀ (show 0 ≤ Y u from quad_nonneg _) (h₁ u) 4
    refine hu.trans ?_
    change (X u+b)^4 ≤ _
    rcases le_total (X u) b with h | h
    · have hh := pow_le_pow_left₀ (add_nonneg (show 0 ≤ X u from quad_nonneg _) hb)
        (add_le_add h le_rfl) 4
      linarith only [hh,pow_nonneg (show 0 ≤ X u from quad_nonneg _) 4]
    · have hh := pow_le_pow_left₀ (add_nonneg (show 0 ≤ X u from quad_nonneg _) hb)
        (add_le_add le_rfl h) 4
      linarith only [hh,pow_nonneg hb 4]
  have h₃ : (∑ u, X u ^ 4) / m ≤ b ^ 4 :=
    (fourthMean_pow _).symm.trans_le (pow_le_pow_left₀ (phaseCharge_nonneg _ _) hA 4)
  have h₄ : (∑ _u : Fin m, b ^ 4) / m ≤ b ^ 4 := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [pow_nonneg hb]
    · rw [mul_div_cancel_left₀ _ (by positivity)]
  refine le_of_pow_le_pow_left₀ four_ne_zero (by positivity) ?_
  change fourthMean Y ^ 4 ≤ _
  rw [fourthMean_pow]
  refine (div_le_div_of_nonneg_right (sum_le_sum fun u _ => h₂ u) (Nat.cast_nonneg m)).trans ?_
  rw [← mul_sum,sum_add_distrib,mul_div_assoc,add_div]
  linarith only [h₃,h₄,pow_nonneg hb 4]

theorem phase_zero (hF : F.Symmetric) (h₀ : F.τ = 0) (step : V × Fin m ≃ Fin K)
    (start : V → Fin m → ℕ) (γ : Fin K → ℝ) (f : V → α) :
    phaseCharge (initialPhase F step start γ) f ≤
      quad (fun t => norm 4 (keep (fun _ y => f y = t) (Matrix.of (F.two 0)))) := by
  have he (u) : initialPhase F step start γ u = Matrix.of (F.two 0) := by
    ext x y
    simp [initialPhase,Flow.frozenTwo,Flow.still,h₀]
  refine le_of_pow_le_pow_left₀ four_ne_zero (quad_nonneg _) ?_
  rw [phaseCharge_pow,quad_pow]
  simp only [initialPhase_mark hF]
  simp only [he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Nat.cast_zero,div_zero]
    exact sum_nonneg fun _ _ => pow_nonneg (norm_nonneg _ _) _
  · rw [mul_div_cancel_left₀ _ (by positivity)]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low
end
