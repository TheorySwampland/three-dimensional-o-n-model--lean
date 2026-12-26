module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Piece
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith

/-! The square-summable moving pieces and the third coefficient. A single marked
Hilbert–Schmidt estimate gives all the gains for the unmarked matrix. See
positive/insert.md (3), (7)–(9). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift

open Matrix Finset Schatten
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert
  (Scale NewGain SumGain)

variable {V Ω : Type} [Fintype V] [DecidableEq V] [Fintype Ω]
  {T : Schatten.Tree Ω} {K J ℓ d : ℕ} [NeZero d] {Λ : Scale V}
  {N : ℕ → ℕ} {fixed : ∀ M, ℕ → Fin (N M)} {θ γ E : ℝ}
  {I : Option (Set V)} {α α' : Ω → ℝ}
  {X : Option (Set V) → Ω → Matrix (Fin K) (Fin d → Slot V K) ℝ}

/-- Bounds of one power on every first-slot cell. -/
def Local (Λ : Scale V) (p : ℝ) (X : Option (Set V) → Matrix (Fin K) (Fin d → Slot V K) ℝ)
    (a θ : ℝ) : Prop :=
  norm p (X none) ≤ a ∧ ∀ k, 2^k ≤ Λ.T+1 → ∀ c < 2^k,
    norm p (X (some (zone Λ k c))) ≤ a * (((1:ℝ)/2)^k)^θ

/-- The gain and both cost estimates from square summability and the first-slot bounds. -/
theorem moving_piece (hr : RankPlan Λ J ℓ) (hd : d ≤ 6)
    (hθ : 0 ≤ θ) (he : 4*E ≤ Λ.A/2 * θ) (hE : (d:ℝ)+3 ≤ 4*E)
    (hA : ∀ I, Cut.Adapted T K Fin.val (X I))
    (hX : ∀ ω, MarkedColumns fun I => X I ω)
    (h : ∀ ω, Local Λ 2 (fun I => X I ω) (α ω) θ)
    (h' : ∀ ω, norm 2 (X I ω) ≤ α' ω) :
    let a := fun ω => 2 * 4^θ * α ω
    Piece T fixed γ E Λ ℓ I X a α' ∧ TwinPiece Λ ℓ E I X a α' ∧
      ∀ ω, NewGain (fine K Λ) (rankBase Λ) ℓ 2 (X none ω) (a ω) (4*E) := by
  have h₁ (ω) := (hX ω).newGain hr hd (by norm_num : (1:ℝ) < 2) hθ he (h ω).1 (h ω).2
  have h₂ : E ≤ 4*E := by linarith [Nat.cast_nonneg (α := ℝ) d]
  refine ⟨⟨Cut.Ready.of_two (hA none) (fun ω => (h₁ ω).1),Cut.Ready.of_two (hA I) h',
    (fun ω => (h₁ ω).four.mono (rankBase_pos Λ) le_rfl h₂),fun ω => ?_⟩,
    ⟨fun ω => .inr (h₁ ω),fun ω => .inr (h' ω)⟩,h₁⟩
  exact ((h₁ ω).mono (rankBase_pos Λ) le_rfl
    (show 2 * (((d:ℝ)+3)/2) ≤ 4*E by linarith)).sum

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift
end
