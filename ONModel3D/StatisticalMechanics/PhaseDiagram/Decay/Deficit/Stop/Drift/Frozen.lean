module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Phase
import Mathlib.Tactic.Linarith

/-! Static low coefficients with their time and window estimates, including the stronger
marked new-slot gain for the third cumulant in the double insertion. See positive/pinch.md
(6), positive/creation.md (6). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift

open Matrix Finset Schatten
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert (Scale)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Cut
  (divide refined Ready Adapted)

variable {V C Ω : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C] [Fintype Ω]
  {T : Schatten.Tree Ω} {K m d J ℓ : ℕ} [NeZero d] {Λ : Scale V} {l a θ γ σ x E : ℝ}
  {site : Fin K → V} {step : V × Fin m ≃ Fin K} {τ : Ω → ℕ} {w : Ω → Fin K → ℝ}
  {e : (Fin d → V) ≃ C} {p : C → V} {A : Ω → Fin m → Matrix V C ℝ}
  {I : Option (Set V)} (H : Phase site step τ w e p A Λ l a θ γ)

include H in
theorem Phase.piece (hr : RankPlan Λ J ℓ) (hd : d ≤ 6)
    (hm : ∀ ω, MarkedColumns fun I => frozen site step τ w e p A I ω)
    (hk : ∀ I, Adapted T K Fin.val (frozen site step τ w e p A I))
    (he : ((d:ℝ)+3)/2 ≤ Λ.A/2 * γ) (hE : E ≤ Λ.A/2 * θ)
    (hx : 0 < x) (hx1 : x ≤ 1) (hσ : 0 ≤ σ) (hσ' : 2*σ ≤ θ)
    (hI : ∀ ω, size p (A ω) I ≤ a * x^θ) :
    Piece T (refined (divide step (height Λ)) K) γ E Λ ℓ I (frozen site step τ w e p A)
      (fun _ => phasePrice l a) (fun _ => phasePrice l a * x^σ) := by
  have h₁ := H.ready (hk none) (x := 1) (σ := 0) zero_lt_one le_rfl le_rfl
    (by simpa only [mul_zero] using H.power) fun ω => by
      simpa only [Real.one_rpow,mul_one] using (H.bound ω).plain
  simp only [Real.one_rpow,mul_one] at h₁
  exact ⟨h₁,H.ready (hk I) hx hx1 hσ hσ' hI,fun ω =>
    (H.newGain hr hd hm ω).mono (rankBase_pos Λ) le_rfl hE,H.sumGain hr hd hm he⟩

include H in
omit [Fintype Ω] in
theorem Phase.twin (hr : RankPlan Λ J ℓ) (hd : d ≤ 6)
    (hm : ∀ ω, MarkedColumns fun I => frozen site step τ w e p A I ω)
    (hE : E + 3*Λ.A/16 ≤ Λ.A/2 * θ * (1-1/10))
    (hx : 0 < x) (hx1 : x ≤ 1) (hσ : 10*σ ≤ θ)
    (hI : ∀ ω, size p (A ω) I ≤ a * x^θ) :
    TwinPiece Λ ℓ E I (frozen site step τ w e p A)
      (fun _ => phasePrice l a) (fun _ => phasePrice l a * x^σ) := by
  constructor
  · intro ω
    have h₁ := H.newGain hr hd hm ω
    exact .inl (h₁.mono (rankBase_pos Λ) le_rfl (by
      nlinarith [mul_nonneg Λ.A_nonneg H.power]))
  · intro ω
    have h₁ := H.newGain hr hd hm ω
    have h₂ := (H.norm_le ω I).trans (mul_le_mul_of_nonneg_left (hI ω) (by positivity))
    have h₃ := (hm ω).interpolate (by norm_num : (1:ℝ) < 4) I h₁ h₂
      (by norm_num : (0:ℝ) ≤ 1/10) (by norm_num)
    exact .inl (h₃.mono (rankBase_pos Λ) (phasePrice_interp (H.bound ω).nonneg l hx hx1 hσ) hE)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift
end
