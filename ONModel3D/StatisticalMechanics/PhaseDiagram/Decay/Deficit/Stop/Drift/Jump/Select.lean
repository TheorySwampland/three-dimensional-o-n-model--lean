module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Jump.Tensor
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift.Multiply

/-! Eighth norm at the current step. The gain for the unmarked new kernel gives a
bounded operator on all old vectors. The opposite case uses the old windows and the split
Gram bound. See onset/jump.md and positive/insert.md (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift

open Matrix Finset Schatten Endpoint Ladder
open Report (Record)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Walk (Entry)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert (Scale Pick Old)
open scoped Classical

open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert
  (Level NewGain EightOn oneRow length observed sameTable)

theorem select_eight {A : ℝ} (hA : 1 ≤ A) (d : ℕ) [NeZero d] (hd : d ≤ 6) : ∃ D, 0 < D ∧
    ∀ {V C : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
      {Λ : Scale V} {K J ℓ : ℕ}, Λ.A = A → RankPlan Λ J ℓ → ∀ (t : Bool)
      {κ : (Fin d → Slot V K) → ℝ} {Y : Matrix (Old (Slot V K) (J+1)) C ℝ} {α η : ℝ},
      norm 2 (oneRow κ) ≤ α → norm 8 Y ≤ η → Level (fun _ : Unit => Y) →
      (NewGain (fine K Λ) (rankBase Λ) ℓ 2 (oneRow κ) α (2*((d:ℝ)+3)) ∨
        EightOn (fine K Λ) (rankBase Λ) ℓ Y η (((d:ℝ)+3)/2)) →
      norm 8 (select Λ d t κ Y) ≤ D * price Λ * (α * η) := by
  obtain ⟨D,hD,h⟩ := Insert.multiply_bound hA d
  obtain ⟨E,hE,h'⟩ := Insert.same_eight hA d
  refine ⟨D+E,by positivity,fun {V C} _ _ _ _ {Λ K J ℓ} hΛ hR t {κ Y α η} hκ hY hs hg => ?_⟩
  have hα := (norm_nonneg _ _).trans hκ
  have hη := (norm_nonneg _ _).trans hY
  have hv := Λ.v_pos
  have hp := price_pos Λ
  rcases hg with hg | hg
  · let c := D * price Λ * α
    have hc : 0 ≤ c := by unfold c; positivity
    have h₁ (z : C → ℝ) :
        length (select Λ d t κ Y *ᵥ z) ≤ c * length (Y *ᵥ z) := by
      rw [select_mulVec]
      have h₂ := h (Λ := fine K Λ) hΛ ((hR.fine K).toRanks hd) (choose d t) hg (f := Y *ᵥ z)
        fun k y a => by
          simp only [mulVec,dotProduct]
          exact sum_congr rfl fun i _ => congrArg (· * z i) (hs () k y a i)
      have h₃ : 0 ≤ length (Y *ᵥ z) := Real.sqrt_nonneg _
      exact h₂.trans ((mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hR.price_le hd) (mul_nonneg hα h₃)) hD.le).trans_eq
          (by unfold c; ring))
    have h₂ := norm_le_of_values (by norm_num : (2:ℝ) ≤ 8) (sq_nonneg c)
      (N := select Λ d t κ Y) (M := Y) fun z => by
        rw [← length_mulVec_sq,← length_mulVec_sq,← mul_pow]
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (h₁ z) _
    rw [Real.sqrt_sq hc] at h₂
    refine h₂.trans ?_
    calc _ ≤ c * η := mul_le_mul_of_nonneg_left hY hc
      _ = D * price Λ * (α * η) := by unfold c; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hE.le) hp.le) (mul_nonneg hα hη)
  · have h₁ := h' (Λ := fine K Λ) hΛ ((hR.fine K).toRanks hd) (choose d t) hκ hη hs hg
    have h₂ : observed (Insert.insertion (fine K Λ) (choose d t)
        (sameTable (oneRow κ) fun _ => Y)) =
          (select Λ d t κ Y).submatrix (Equiv.punitProd _) id := rfl
    rw [h₂,Insert.norm_rows] at h₁
    refine h₁.trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (le_add_of_nonneg_left hD.le) (hR.price_le hd)
        (mul_nonneg (inv_nonneg.mpr (pow_nonneg hv.le d)) (Real.sqrt_nonneg _)) (add_nonneg hD.le hE.le))
      (mul_nonneg hα hη)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift
end
