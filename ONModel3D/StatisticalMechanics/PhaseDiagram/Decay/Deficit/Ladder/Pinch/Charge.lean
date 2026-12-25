module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Pinch.Cut
import Mathlib.Algebra.Order.Star.Real

/-! The two static matrices of positive/pinch.md (6). The fourth charge for a partition of
the rows is controlled by the corresponding initial data. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low

open Matrix Finset Schatten

variable {Ω V C α : Type} [Fintype Ω] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  [Fintype α] [DecidableEq α] {K m : ℕ}

omit [DecidableEq V] in
theorem phaseCharge_nonneg (T : Fin m → Matrix V C ℝ) (f : V → α) : 0 ≤ phaseCharge T f :=
  Real.sqrt_nonneg _

/-- A coarser estimate with no restriction on a coordinate. -/
theorem phaseCharge_le (T : Fin m → Matrix V C ℝ) (f : V → α) :
    phaseCharge T f ≤ fourthMean (fun u => norm 4 (T u)) := by
  refine le_of_pow_le_pow_left₀ four_ne_zero (Real.sqrt_nonneg _) ?_
  rw [phaseCharge_pow, fourthMean_pow]
  exact div_le_div_of_nonneg_right (sum_le_sum fun u _ => sum_rowPart_four f _) (Nat.cast_nonneg _)

/-- In the second static matrix the third cumulants are constant across all phases. -/
theorem phaseCharge_three (F : Flow V K) (f : V → α) :
    phaseCharge (fun _ : Fin m => initThree F) f ≤
      quad (fun t => startThree F (fun x => f x = t)) := by
  let x (t : α) := norm 4 (rowPart f t (initThree F))
  have h1 : phaseCharge (fun _ : Fin m => initThree F) f ≤ quad x := by
    refine le_of_pow_le_pow_left₀ four_ne_zero (quad_nonneg _) ?_
    rw [phaseCharge_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, quad_pow]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [Nat.cast_zero, div_zero]
      exact sum_nonneg fun _ _ => pow_nonneg (norm_nonneg _ _) _
    · rw [mul_div_cancel_left₀ _ (by exact_mod_cast hm.ne')]
  refine h1.trans (quad_mono (fun _ => norm_nonneg _ _) fun t => ?_)
  have h2 : rowPart f t (initThree F) = keep (fun x _ => f x = t) (initThree F) := by
    ext i j
    simp only [rowPart_apply, keep, of_apply]
    split_ifs <;> rfl
  rw [show x t = _ from congrArg (norm 4) h2]
  exact le_add_of_nonneg_right (norm_nonneg 4 _)

omit [Fintype α] in
/-- The first static matrix is symmetric before taking its observation rows. -/
theorem initialPhase_mark {F : Flow V K} (hF : F.Symmetric) (step : V × Fin m ≃ Fin K)
    (start : V → Fin m → ℕ) (γ : Fin K → ℝ) (u : Fin m) (f : V → α) (t : α) :
    norm 4 (rowPart f t (initialPhase F step start γ u)) =
      norm 4 (keep (fun _ y => f y = t) (initialPhase F step start γ u)) := by
  rw [← norm_transpose (by norm_num : (1:ℝ) ≤ 4) (rowPart _ _ _)]
  congr 1
  ext i j
  simp only [transpose_apply, rowPart_apply, keep, of_apply, initialPhase, Flow.frozenTwo]
  rw [min_comm (start j u) (start i u), (still_symmetric hF).two]
  split_ifs <;> rfl

/-- The fourth mean used for the first static matrix needs no union bound over the phases. -/
theorem phaseCharge_moment (r : ℕ) (hr : 1 ≤ r) {κ : ℝ} (hκ : 0 < κ) (l : ℝ) : ∃ C, 0 ≤ C ∧
    ∀ {Ω V α : Type} [Fintype Ω] [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α]
      {T : Schatten.Tree Ω}, T.Regular κ → ∀ {K m N : ℕ} {ε : ℕ → Ω → ℝ}, Row.Noise T K ε →
      ∀ {F : Ω → Flow V K} {c : Fin K → Ω → ℝ} {step : V × Fin m ≃ Fin K} {start : V → Fin m → ℕ}
        {γ : Ω → Fin K → ℝ} {δ₁ : Ω → Fin K → V → ℝ} {δ₂ : Ω → Fin K → V → V → ℝ},
        Family T ε F c step start γ δ₁ δ₂ l N → (∀ k : Fin K, T.Known k.val fun ω => γ ω k) →
        (∀ ω ω', (F ω).three 0 = (F ω').three 0) → ∀ (f : V → α) {k₂ k₃ : ℝ}, 0 ≤ k₂ → 0 ≤ k₃ →
        (∀ ω, quad (fun t => norm 4 (keep (fun _ y => f y = t) (Matrix.of ((F ω).two 0)))) ≤ k₂) →
        (∀ ω, quad (fun t => startThree (F ω) (fun x => f x = t)) ≤ k₃) →
        T.moment (4*r) (fun ω => phaseCharge (initialPhase (F ω) step start (γ ω)) f) ≤
          C * (k₂ + k₃) := by
  obtain ⟨D,hD,h⟩ := initialPhase_moment r hr hκ l
  refine ⟨D,hD,fun {Ω V α} _ _ _ _ _ {T} hT {K m N ε} hε
    {F c step start γ δ₁ δ₂} H hγ h0 f {k₂ k₃} p₂ p₃ s₂ s₃ => ?_⟩
  refine moment_fourthMean T hr (by positivity) fun u => ?_
  have h1 (ω : Ω) := initialPhase_mark (H.symmetric ω) step start (γ ω) u f
  simp only [h1]
  exact h hT hε H hγ h0 (fun t x => f x = t) p₂ p₃ s₂ s₃ u

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low
end
