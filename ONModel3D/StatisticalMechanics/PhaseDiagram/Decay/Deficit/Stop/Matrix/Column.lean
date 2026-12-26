module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Matrix.Budget

/-! The last loss, and a common upper bound on all frozen cuts after the stop. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control

open MeasureTheory Report Ladder Endpoint Finset Matrix


open Schatten (norm frozen cut lift Below Kernel raise held live halted Rough)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {s w : ℝ} {K J R : ℕ}

namespace Board

variable {P : Board μ s w R K J} {S : Low.Stop P.T} {act : ℕ → Record K → Prop}

variable {p δ B a C D : ℝ}

theorem sqrt_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : √(x+y) ≤ √x + √y := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  rw [add_sq,Real.sq_sqrt hx,Real.sq_sqrt hy]
  exact add_le_add_left (le_add_of_nonneg_right (by positivity)) _

theorem waste_step (P : Board μ s w R K J) (I : Mark R) (k : ℕ) (ξ : Record K) :
    P.waste I (k+1) ξ ≤ P.waste I k ξ +
      √(norm 4 (lift Report.final (P.coeff I) Report.table k (P.loss k ξ))) := by
  rw [waste,waste,sum_range_succ]
  exact (Real.sqrt_le_sqrt (Schatten.norm_add_le (by norm_num) _ _)).trans
    (sqrt_add (Schatten.norm_nonneg _ _) (Schatten.norm_nonneg _ _))

theorem Budget.loss (h : P.Budget S act p δ B a C D) (I : Mark R) :
    One S.chance.tree p δ B (lastCost a C D) I (fun ξ => P.waste I (S.time ξ) ξ) := by
  refine ⟨fun _ => Real.sqrt_nonneg _,fun ξ => ?_,?_⟩
  · change _ ≤ lastCost a C D * width δ I
    have h₀ := h.ha
    have hw := width_pos δ I
    cases he : S.time ξ with
    | zero =>
      rw [waste,range_zero,sum_empty,Schatten.norm_zero (by norm_num),Real.sqrt_zero]
      unfold lastCost
      positivity
    | succ k =>
      have hk : k < S.time ξ := by omega
      have h₁ := (P.waste_le_charge a I k ξ).trans (add_le_add (h.early I ξ k hk)
        (allowance_le h₀ (δ/2) I))
      refine (P.waste_step I k ξ).trans ((add_le_add h₁
        (h.increment I ⟨k,hk.trans_le (S.le ξ)⟩ ξ hk).2).trans ?_)
      unfold width lastCost at *
      linarith
  · refine (h.charge I _ (fun _ => Real.sqrt_nonneg _) (fun ξ =>
      (P.waste_le_charge a I _ ξ).trans
        (le_add_of_nonneg_right (Real.rpow_nonneg I.size_pos.le _)))).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (lastCost_le a C D)
      (zero_le_one.trans h.hB)) (Real.rpow_nonneg I.size_pos.le _)

/-- All live and all subsequent cuts. -/
def Column (P : Board μ s w R K J) (S : Low.Stop P.T) (act : ℕ → Record K → Prop)
    (p δ B c : ℝ) : Prop :=
  ∀ I : Mark R, ∃ M : Record K → Matrix (Cell J K ↥(slab s w R)) (Cell J K ↥(slab s w R)) ℝ,
    (∀ ξ, (M ξ).PosSemidef) ∧ (∀ k ≤ K, ∀ ξ, Below (cut Report.final k
      (frozen Report.final (P.coeff I) Report.table (fun j => halted act P.G j ξ) k)) (M ξ)) ∧
      One S.chance.tree p δ B c I (fun ξ => √(norm 4 (M ξ)))

theorem column (a C D : ℝ) (ha : 0 ≤ a) : ∃ c > 0,
    ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {s w : ℝ} {K J R : ℕ}
    {P : Board μ s w R K J} {S : Low.Stop P.T} {act : ℕ → Record K → Prop}
    {p δ B : ℝ}, P.Budget S act p δ B a C D → P.Column S act p δ B c := by
  obtain ⟨c,hc,hh⟩ := Schatten.exists_cut
  refine ⟨a+2+√c*lastCost a C D,by unfold lastCost; positivity,
    fun {Ω} _ {μ s w K J R P S act p δ B} h I => ?_⟩
  obtain ⟨M,hM,h₁,h₂⟩ := h.former I
  choose N hN h₃ h₄ using fun ξ => hh Report.final K (fun x => Nat.le_of_lt_succ x.2.2.isLt)
    _ (P.current_pos I ξ (S.time ξ))
  refine ⟨fun ξ => M ξ + N ξ,fun ξ => (hM ξ).add (hN ξ),fun k hk ξ => ?_,?_⟩
  · rcases lt_or_ge k (S.time ξ) with hl | hl
    · rw [h.stop.frozen_eq I ξ hl.le]
      exact (h₁ ξ ⟨k,hl.trans_le (S.le ξ)⟩ hl).trans
        (by rw [Below,add_sub_cancel_left]; exact hN ξ)
    · rw [h.stop.last I ξ hl hk]
      exact (h₄ ξ k hk).trans (by rw [Below,add_sub_cancel_right]; exact hM ξ)
  · have hp : 1 ≤ p := one_le_two.trans h.hp
    have hp' := zero_lt_one.trans_le hp
    have h₅ := (h.terminal I).scale hp' (Real.sqrt_nonneg c)
    refine (h₂.add hp h₅).le hp'.le (fun _ => Real.sqrt_nonneg _) fun ξ => ?_
    refine (Real.sqrt_le_sqrt (Schatten.norm_add_le (by norm_num) _ _)).trans
      ((sqrt_add (Schatten.norm_nonneg _ _) (Schatten.norm_nonneg _ _)).trans (add_le_add le_rfl ?_))
    rw [← Real.sqrt_mul hc.le]
    exact Real.sqrt_le_sqrt (h₃ ξ)

end Board

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control
end
