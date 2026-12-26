module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Flow.Shift

/-! Separate the error of the initial density from the errors of the observations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low

open Matrix Finset Schatten

variable {V : Type} {K m N : ℕ} {Z₂ : V → V → ℝ} {Z₃ : V → V → V → ℝ}
  {F : Flow V K} {step : V × Fin m ≃ Fin K} {start : V → Fin m → ℕ}
  {γ : Fin K → ℝ} {δ₁ : Fin K → V → ℝ} {δ₂ : Fin K → V → V → ℝ} {l : ℝ}

variable [Fintype V] [DecidableEq V]

theorem errOne_shift (F : Flow V K) (Z₂ : V → V → ℝ) (Z₃ : V → V → V → ℝ)
    (step : V × Fin m ≃ Fin K) (hm : 0 < m) (hγ : ∀ k, γ k ^ 2 ≤ l / m) (hl : 0 ≤ l)
    (N : ℕ) (I : V → Prop) :
    errOne (F.rebase Z₂ Z₃) m (shiftOne F Z₂ step γ δ₁) l N I ≤
      errOne F m δ₁ l N I +
      2 * (√l * norm 2 (keep (fun _ x => I x) (Matrix.of (F.two 0) - Matrix.of Z₂))) := by
  rw [errOne,errOne,Flow.rebase_moveTwo,add_assoc,← mul_add]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (shift_le step hm hγ hl F.τ (Matrix.of δ₁) (Matrix.of (F.two 0) - Matrix.of Z₂) I)
    zero_le_two)

theorem errTwo_shift (F : Flow V K) (Z₂ : V → V → ℝ) (Z₃ : V → V → V → ℝ)
    (step : V × Fin m ≃ Fin K) (hm : 0 < m) (hγ : ∀ k, γ k ^ 2 ≤ l / m) (hl : 0 ≤ l)
    (N : ℕ) (I : V → Prop) :
    errTwo (F.rebase Z₂ Z₃) m (shiftTwo F Z₃ step γ δ₂) l N I ≤
      errTwo F m δ₂ l N I +
      2 * (√l * norm 2 (keep (fun _ x => I x.1)
        (initThree F - Matrix.of fun z x => Z₃ z x.1 x.2))) := by
  rw [errTwo,errTwo,Flow.rebase_moveThree,add_assoc,← mul_add]
  have h₁ := shift_le (X := V × V) step hm hγ hl F.τ (Matrix.of fun k x => δ₂ k x.1 x.2)
    (initThree F - Matrix.of fun z x => Z₃ z x.1 x.2) (fun x => I x.1)
  simp only [Matrix.sub_apply,Matrix.of_apply,initThree] at h₁
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h₁ zero_le_two)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low
end
