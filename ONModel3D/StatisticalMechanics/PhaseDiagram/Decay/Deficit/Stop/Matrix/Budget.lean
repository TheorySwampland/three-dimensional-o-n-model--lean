module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Matrix.Increment

/-! One-label estimates through the last live loss and on the terminal current. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control

open MeasureTheory Report Ladder Endpoint Finset Matrix


open Schatten (norm frozen cut lift Below Kernel raise held live halted Rough)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {s w : ℝ} {K J R : ℕ}

namespace Board

variable {P : Board μ s w R K J} {S : Low.Stop P.T} {act : ℕ → Record K → Prop}

/-- Common inputs to the estimates of the loss, the majorants and the rectangular
martingale. The strong diagonal estimate is allowed a fixed enlargement. -/
structure Budget (P : Board μ s w R K J) (S : Low.Stop P.T) (act : ℕ → Record K → Prop)
    (p δ B a C D : ℝ) : Prop where
  stop : AtStop (P := P) S act
  hp : 2 ≤ p
  hδ : 0 ≤ δ
  hB : 1 ≤ B
  ha : 0 ≤ a
  hD : 0 ≤ D
  init : ∀ I, One S.chance.tree p δ B 3 I (P.initial I)
  major : Majorants S P.Q P.site P.m J P.Λ p δ B C
  heat : HeatBound S P.Q P.site P.m J P.Λ p δ B 3
  drift : P.Drift S act p δ B D
  former : ∀ I, ∃ M : Record K → Matrix (Cell J K ↥(slab s w R)) (Cell J K ↥(slab s w R)) ℝ,
    (∀ ξ, (M ξ).PosSemidef) ∧
    (∀ ξ, ∀ k : Fin K, k.val < S.time ξ → Below (P.current I ξ k) (M ξ)) ∧
    One S.chance.tree p δ B (a+2) I (fun ξ => √(norm 4 (M ξ)))
  early : ∀ I ξ, ∀ k < S.time ξ, P.charge a I k ξ ≤ width δ I
  charge : ∀ I (Z : Record K → ℝ), (∀ ξ, 0 ≤ Z ξ) →
    (∀ ξ, Z ξ ≤ P.charge a I (S.time ξ) ξ + allowance a I + I.size^δ) →
    S.chance.tree.moment p Z ≤ (a+2)*B*I.size^δ

variable {p δ B a C D : ℝ}

theorem budget {f : ℕ → Record K → Prop} {d t : ℝ} {hp : 0 < p} {ht : 0 < t}
    (hs : AtStop (P := P) S act) (hp' : 2 ≤ p) (hδ : 0 ≤ δ) (hB : 1 ≤ B)
    (ha : 0 ≤ a) (hD : 0 ≤ D) (hw : P.Start δ d) (hd : d ≤ 1)
    (hc : Majorants S P.Q P.site P.m J P.Λ p δ B C)
    (hh : HeatBound S P.Q P.site P.m J P.Λ p δ B 3) (hf : P.Drift S act p δ B D)
    (hr : Ready (P := P) S f a δ)
    (h : ((P.price f a S).tests hp δ ht).Bounded S.chance.tree B) :
    P.Budget S act p δ B a C D :=
  ⟨hs,hp',hδ,hB,ha,hD,hw.one hd hp hδ hB S,hc,hh,hf,
    hr.diagonal ha (by linarith) hδ hB h,hr.charge_le,
    fun I _ => charge_moment h ha (by linarith) hB I⟩

/-- Uniform cost used for both terminal square roots. -/
def lastCost (a C D : ℝ) := a+5+√(jumpCost C D)

theorem lastCost_le (a : ℝ) (C D : ℝ) : a+2 ≤ lastCost a C D := by
  unfold lastCost
  linarith [Real.sqrt_nonneg (jumpCost C D)]

namespace Budget

variable (h : P.Budget S act p δ B a C D)

theorem increment (h : P.Budget S act p δ B a C D)
    (I : Mark R) (k : Fin K) (ξ : Record K) (hk : k.val < S.time ξ) :
    √(norm 4 (P.current I ξ (k.val+1))) ≤ √(jumpCost C D)*width δ I ∧
    √(norm 4 (lift Report.final (P.coeff I) Report.table k (P.loss k ξ))) ≤
      √(jumpCost C D)*width δ I := by
  obtain ⟨h₁,h₂⟩ := increment_le h.stop h.major h.heat h.drift I k ξ hk
  have h₃ : √(jumpCost C D * width δ I ^ 2) = √(jumpCost C D)*width δ I := by
    rw [Real.sqrt_mul (jumpCost_pos C h.hD).le,Real.sqrt_sq (width_pos _ _).le]
  exact ⟨(Real.sqrt_le_sqrt h₁).trans_eq h₃,(Real.sqrt_le_sqrt h₂).trans_eq h₃⟩

include h in
theorem terminal (I : Mark R) :
    One S.chance.tree p δ B (lastCost a C D) I
      (fun ξ => √(norm 4 (P.current I ξ (S.time ξ)))) := by
  refine ⟨fun _ => Real.sqrt_nonneg _,fun ξ => ?_,?_⟩
  · change _ ≤ lastCost a C D * width δ I
    have h₁ := h.ha
    have h₂ := width_pos δ I
    cases he : S.time ξ with
    | zero =>
      have h₃ : P.current I ξ 0 =
          frozen Report.final (P.coeff I) Report.table (fun j => P.G j ξ) 0 := by
        rw [current,Schatten.cut_eq_self fun _ _ _ => ⟨Nat.zero_le _,Nat.zero_le _⟩]
      rw [h₃]
      exact ((h.init I).weak ξ).trans (mul_le_mul_of_nonneg_right
        (by unfold lastCost; linarith [Real.sqrt_nonneg (jumpCost C D)]) h₂.le)
    | succ k =>
      have hk : k < S.time ξ := by omega
      exact (h.increment I ⟨k,hk.trans_le (S.le ξ)⟩ ξ hk).1.trans
        (mul_le_mul_of_nonneg_right (by unfold lastCost; linarith) h₂.le)
  · refine (h.charge I _ (fun _ => Real.sqrt_nonneg _) (fun ξ =>
      ((P.current_le I ξ _).trans (P.common_le_charge a I _ ξ)).trans
        (le_add_of_nonneg_right (Real.rpow_nonneg I.size_pos.le _)))).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (lastCost_le a C D)
      (zero_le_one.trans h.hB)) (Real.rpow_nonneg I.size_pos.le _)

end Budget
end Board

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control
end
