module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Matrix.Prefix
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Joint.Seed

/-! A single discrete loss and the new current block share a positive upper bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control

open MeasureTheory Report Ladder Endpoint Finset Matrix


open Schatten (norm frozen cut lift Below Kernel raise held live halted Rough)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {s w : ℝ} {K J R : ℕ}

namespace Board

variable {P : Board μ s w R K J} {S : Low.Stop P.T} {act : ℕ → Record K → Prop}

variable {p δ B C D d : ℝ}

def jumpCost (C D : ℝ) := C^2 + 6 + 2*D

theorem jumpCost_pos (C : ℝ) (hD : 0 ≤ D) : 0 < jumpCost C D := by
  unfold jumpCost
  positivity

/-- The current and the loss after a step are positive and sum to the preceding
current plus the noise and drift. This estimate does not require tiny steps. -/
theorem increment_le (hs : AtStop (P := P) S act)
    (hc : Majorants S P.Q P.site P.m J P.Λ p δ B C)
    (hh : HeatBound S P.Q P.site P.m J P.Λ p δ B 3) (hd : P.Drift S act p δ B D)
    (I : Mark R) (k : Fin K) (ξ : Record K) (hk : k.val < S.time ξ) :
    norm 4 (P.current I ξ (k.val+1)) ≤ jumpCost C D * (width δ I)^2 ∧
    norm 4 (lift Report.final (P.coeff I) Report.table k (P.loss k ξ)) ≤
      jumpCost C D * (width δ I)^2 := by
  obtain ⟨M,_,h₁,h₂⟩ := hc I
  have h₃ : norm 4 (lift Report.final (P.coeff I) Report.table k (P.G k ξ)) ≤
      (C * width δ I)^2 := by
    refine (Schatten.norm_mono (by norm_num) (Schatten.lift_pos (P.kernel k ξ) k)
      (h₁ ξ k hk)).trans ?_
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) (h₂.weak ξ) 2
    rwa [Real.sq_sqrt (Schatten.norm_nonneg _ _)] at h
  have h₄ : |S.chance.noise k ξ| ≤ 2 := by
    have h := S.chance.is_noise.upper k k.isLt ξ
    rw [← sq_abs] at h
    nlinarith
  have h₅ : norm 4 (S.chance.noise k ξ • P.block I I k ξ) ≤
      2*(3 * width δ I * width δ I) := by
    rw [Schatten.norm_smul (by norm_num)]
    exact mul_le_mul h₄ ((P.block_le I I k (S.time ξ) ξ hk).trans ((hh I I).weak ξ))
      (Schatten.norm_nonneg _ _) zero_le_two
  have h₆ : norm 4 (P.current I ξ (k.val+1) +
      lift Report.final (P.coeff I) Report.table k (P.loss k ξ)) ≤
      jumpCost C D * (width δ I)^2 := by
    rw [P.increment S]
    refine (Schatten.norm_add_le (by norm_num) _ _).trans
      ((add_le_add ((Schatten.norm_add_le (by norm_num) _ _).trans (add_le_add h₃ h₅))
        (hd.single hs I I k ξ hk)).trans_eq ?_)
    unfold jumpCost
    ring
  have h₇ := P.current_pos I ξ (k.val+1)
  have h₈ := Schatten.lift_pos (e := Report.final) (c := P.coeff I) (p := Report.table)
    (P.loss_kernel k ξ) k
  exact ⟨(Schatten.norm_mono (by norm_num) h₇ (by rw [Below,add_sub_cancel_left]; exact h₈)).trans h₆,
    (Schatten.norm_mono (by norm_num) h₈ (by rw [Below,add_sub_cancel_right]; exact h₇)).trans h₆⟩

def initial (P : Board μ s w R K J) (I : Mark R) (ξ : Record K) : ℝ :=
  √(norm 4 (frozen Report.final (P.coeff I) Report.table (fun k => P.G k ξ) 0))

def Start (P : Board μ s w R K J) (δ d : ℝ) : Prop :=
  ∀ ξ I, P.initial I ξ ≤ allowance 2 I + d*I.size^δ

theorem start_of_warm (hR : P.Λ.T = R)
    (h : Warm P.T P.Q P.site P.Λ.height P.m J P.Λ.L R P.Λ.A P.Λ.v δ d (Mark.label s w)) :
    P.Start δ d := by
  intro ξ I
  unfold initial coeff
  rw [hR,Real.sqrt_eq_rpow]
  exact h ξ I

theorem Start.initial_le (h : P.Start δ d) (I : Mark R) (ξ : Record K) :
    P.initial I ξ ≤ allowance 2 I + d*I.size^δ := by
  exact h ξ I

theorem Start.three (h : P.Start δ d) (hd : d ≤ 1) (I : Mark R) (ξ : Record K) :
    P.initial I ξ ≤ 3 * I.size^δ := by
  refine (h.initial_le I ξ).trans ?_
  linarith [allowance_le zero_le_two δ I,
    mul_le_mul_of_nonneg_right hd (Real.rpow_nonneg I.size_pos.le δ)]

theorem Start.one (h : P.Start δ d) (hd : d ≤ 1) (hp : 0 < p) (hδ : 0 ≤ δ) (hB : 1 ≤ B)
    (S : Low.Stop P.T) (I : Mark R) :
    One S.chance.tree p δ B 3 I (P.initial I) :=
  One.of_const hp hB (by norm_num) hδ (fun _ => Real.sqrt_nonneg _) (h.three hd I)

end Board

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control
end
