module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Flow.Family

/-! The errors added at the change of initial value are Hilbert–Schmidt. The sum over
phases uses the report gain and costs no volume factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low

open Matrix Finset Schatten

variable {V : Type} {K m N : ℕ} {Z₂ : V → V → ℝ} {Z₃ : V → V → V → ℝ}
  {F : Flow V K} {step : V × Fin m ≃ Fin K} {start : V → Fin m → ℕ}
  {γ : Fin K → ℝ} {δ₁ : Fin K → V → ℝ} {δ₂ : Fin K → V → V → ℝ} {l : ℝ}

open scoped Classical

variable [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem repeat_le {X : Type} [Fintype X] [DecidableEq X] (step : V × Fin m ≃ Fin K)
    (hm : 0 < m) (hγ : ∀ k, γ k ^ 2 ≤ l / m) (hl : 0 ≤ l) (τ : ℕ) (M : Matrix V X ℝ) :
    norm 2 (keep (fun k _ => k.val < τ)
      (Matrix.of fun (k : Fin K) x => γ k * M (step.symm k).1 x)) ≤ √l * norm 2 M := by
  refine le_of_pow_le_pow_left₀ two_ne_zero
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _ _)) ?_
  rw [norm_two_sq,mul_pow,Real.sq_sqrt hl,norm_two_sq,← Equiv.sum_comp step,
    Fintype.sum_prod_type,mul_sum]
  refine sum_le_sum fun y _ => ?_
  have h₁ (u : Fin m) (x : X) :
      (keep (fun k _ => k.val < τ) (Matrix.of fun (k : Fin K) x => γ k * M (step.symm k).1 x)
        (step (y,u)) x)^2 ≤ l / m * (M y x)^2 := by
    simp only [keep,of_apply,Equiv.symm_apply_apply]
    split_ifs
    · rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (hγ _) (sq_nonneg _)
    · rw [zero_pow two_ne_zero]
      positivity
  refine (sum_le_sum fun u _ => sum_le_sum fun x _ => h₁ u x).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum,← mul_assoc,
    mul_div_cancel₀ _ (by positivity : (m:ℝ) ≠ 0)]

omit [DecidableEq V] in
theorem shift_le {X : Type} [Fintype X] [DecidableEq X] (step : V × Fin m ≃ Fin K)
    (hm : 0 < m) (hγ : ∀ k, γ k ^ 2 ≤ l / m) (hl : 0 ≤ l) (τ : ℕ)
    (D : Matrix (Fin K) X ℝ) (M : Matrix V X ℝ) (I : X → Prop) :
    norm 2 (keep (fun k x => I x ∧ k.val < τ)
      (Matrix.of fun k x => D k x + γ k * M (step.symm k).1 x)) ≤
      norm 2 (keep (fun k x => I x ∧ k.val < τ) D) +
        √l * norm 2 (keep (fun _ x => I x) M) := by
  have h₁ : keep (fun k x => I x ∧ k.val < τ)
      (Matrix.of fun k x => D k x + γ k * M (step.symm k).1 x) =
      keep (fun k x => I x ∧ k.val < τ) D +
      keep (fun k _ => k.val < τ) (Matrix.of fun k x =>
        γ k * keep (fun _ x => I x) M (step.symm k).1 x) := by
    ext k x
    by_cases hi : I x <;> by_cases hk : k.val < τ <;> simp [keep,hi,hk]
  rw [h₁]
  exact (norm_add_le (by norm_num) _ _).trans (add_le_add le_rfl (repeat_le step hm hγ hl _ _))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low
end
