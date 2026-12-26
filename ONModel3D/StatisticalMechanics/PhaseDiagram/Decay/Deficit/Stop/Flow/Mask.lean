module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Flow.Error
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Low.Mask

/-! Initial-value perturbations after truncation at the last live slot. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low

open Matrix Finset Schatten Endpoint

variable {V : Type} [Fintype V] [DecidableEq V] {K m : ℕ}
  {γ : Fin K → ℝ} {δ₁ : Fin K → V → ℝ} {δ₂ : Fin K → V → V → ℝ} {l : ℝ}

theorem errOne_mask_shift (F : Flow V K) (Z₂ : V → V → ℝ) (Z₃ : V → V → V → ℝ)
    (step : V × Fin m ≃ Fin K) (hm : 0 < m) (hγ : ∀ k, γ k ^ 2 ≤ l / m) (hl : 0 ≤ l)
    (N : ℕ) (I : V → Prop) (site : Fin K → V) :
    errOne (F.rebase Z₂ Z₃) m (maskOne site m (shiftOne F Z₂ step γ δ₁)) l N I ≤
      errOne F m (maskOne site m δ₁) l N I +
      2 * (√l * norm 2 (keep (fun _ x => I x) (Matrix.of (F.two 0) - Matrix.of Z₂))) := by
  refine le_trans ?_ (errOne_shift F Z₂ Z₃ step hm hγ hl N I)
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (norm_two_le fun k x => ?_) zero_le_two)
  by_cases h : count site x (k.val+1) < m
  · simp [keep,maskOne,shiftOne,h]
  · simp [keep,maskOne,h]

theorem errTwo_mask_shift (F : Flow V K) (Z₂ : V → V → ℝ) (Z₃ : V → V → V → ℝ)
    (step : V × Fin m ≃ Fin K) (hm : 0 < m) (hγ : ∀ k, γ k ^ 2 ≤ l / m) (hl : 0 ≤ l)
    (N : ℕ) (I : V → Prop) (site : Fin K → V) :
    errTwo (F.rebase Z₂ Z₃) m (maskTwo site m (shiftTwo F Z₃ step γ δ₂)) l N I ≤
      errTwo F m (maskTwo site m δ₂) l N I +
      2 * (√l * norm 2 (keep (fun _ x => I x.1)
        (initThree F - Matrix.of fun z x => Z₃ z x.1 x.2))) := by
  refine le_trans ?_ (errTwo_shift F Z₂ Z₃ step hm hγ hl N I)
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (norm_two_le fun k x => ?_) zero_le_two)
  by_cases h : count site x.1 (k.val+1) < m ∧ count site x.2 (k.val+1) < m
  · simp [keep,maskTwo,shiftTwo,h]
  · simp only [keep,maskTwo,h,ite_false,Matrix.of_apply,ite_self,abs_zero,abs_nonneg]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low
end
