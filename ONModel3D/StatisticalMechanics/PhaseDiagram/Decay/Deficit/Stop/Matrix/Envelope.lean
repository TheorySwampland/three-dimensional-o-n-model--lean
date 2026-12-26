module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Matrix.Frame

/-! Separating the initial allowance in the common matrix and loss bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control

open MeasureTheory Report Ladder Endpoint Finset Matrix


open Schatten (norm frozen cut lift Below Kernel raise held live halted Rough)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {s w : ℝ} {K J R : ℕ}

namespace Board

variable {P : Board μ s w R K J} {S : Low.Stop P.T} {act : ℕ → Record K → Prop}

def increase (P : Board μ s w R K J) (S : Low.Stop P.T) (act : ℕ → Record K → Prop)
    (I : Mark R) (ξ : Record K) (s : ℕ) :=
  ∑ k ∈ range s, lift Report.final (P.coeff I) Report.table k (fun x y =>
    S.chance.noise k ξ * held (live act) P.H k ξ x y + held (live act) (P.F S) k ξ x y)

/-- The constant multiplying the initial term is independent of the test levels. -/
def Allowance (A : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {s w : ℝ} {K J R : ℕ}
    {P : Board μ s w R K J} {S : Low.Stop P.T} {act : ℕ → Record K → Prop},
    AtStop (P := P) S act → ∀ (I : Mark R) (ξ : Record K)
      (M : Matrix (Cell J K ↥(slab s w R)) (Cell J K ↥(slab s w R)) ℝ),
      M.PosSemidef → (∀ t ≤ K, Below (P.increase S act I ξ t) M) →
      max (common (P.current I ξ) (S.time ξ)) (P.waste I (S.time ξ) ξ) ≤
        √A * (P.initial I ξ + √(norm 4 M))

theorem find_allowance : ∃ A > 0, Allowance A := by
  obtain ⟨A,hA,h⟩ := Schatten.table_bound
  refine ⟨A,hA,fun {Ω} _ {μ s w K J R P S act} hs I ξ M hM hb => ?_⟩
  obtain ⟨h₁,D,hD,h₂,h₃⟩ := h Report.final (P.coeff I) Report.table
    (fun j => halted act P.G j ξ) (fun j x y =>
      S.chance.noise j ξ * held (live act) P.H j ξ x y + held (live act) (P.F S) j ξ x y)
    (fun j => held (live act) P.loss j ξ)
    K (fun a => Nat.le_of_lt_succ a.2.2.isLt) (fun _ => P.kernel _ ξ)
    (fun k => Schatten.held_kernel (fun j η _ => P.loss_kernel j η) k ξ)
    (fun k hk => Schatten.halted_step (P.step S) k hk ξ) M hM hb
  have h₄ : common (P.current I ξ) (S.time ξ) ≤ √(norm 4 D) := by
    refine common_le hD fun t ht => ?_
    specialize h₃ t (ht.trans (S.le ξ))
    rw [hs.frozen_eq I ξ ht] at h₃
    exact h₃
  rw [hs.frozen_eq I ξ (Nat.zero_le _)] at h₁ h₂
  rw [← hs.waste_eq I ξ]
  refine (max_le (h₄.trans (Real.sqrt_le_sqrt h₂)) (Real.sqrt_le_sqrt h₁)).trans ?_
  rw [Real.sqrt_mul hA.le]
  exact mul_le_mul_of_nonneg_left (sqrt_add (Schatten.norm_nonneg _ _) (Schatten.norm_nonneg _ _))
    (Real.sqrt_nonneg _)

variable {A d δ : ℝ}

theorem Allowance.excess (h : Allowance A) (hs : AtStop (P := P) S act)
    (hw : P.Start δ d) (hd : 0 ≤ d) (I : Mark R) (ξ : Record K)
    (M : Matrix (Cell J K ↥(slab s w R)) (Cell J K ↥(slab s w R)) ℝ)
    (hM : M.PosSemidef) (hb : ∀ t ≤ K, Below (P.increase S act I ξ t) M) :
    P.charge (√A * 2) I (S.time ξ) ξ ≤ √A * (d*I.size^δ + √(norm 4 M)) := by
  have h₁ : allowance (√A * 2) I = √A * allowance 2 I := by
    rcases I with _ | I <;> simp [allowance]
  have h₂ : 0 ≤ I.size ^ δ := Real.rpow_nonneg I.size_pos.le _
  refine max_le (by positivity) (sub_le_iff_le_add.mpr ?_)
  change _ ≤ _ + allowance _ _
  rw [h₁]
  refine (h hs I ξ M hM hb).trans ?_
  exact (mul_le_mul_of_nonneg_left (add_le_add_left (hw.initial_le I ξ) _)
    (Real.sqrt_nonneg _)).trans_eq (by ring)

end Board

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control
end
