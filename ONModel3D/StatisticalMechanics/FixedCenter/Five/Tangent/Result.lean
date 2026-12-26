module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Tangent.Plan
import Mathlib.Tactic

/-! Quadratic remainder estimates for the two replica experiments at a fixed time. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Tangent

open MeasureTheory Set Linear Coordinate Transport
open scoped Matrix
open Replica (law)
open Passage (Ready)
open Heat (truncated weightedLoss)

variable {V E κ R : Type} [Fintype V] [Fintype E] [DecidableEq V] [Fintype κ] [Fintype R]
  {u v : E → V} {J s₀ : E → ℝ} {d : V → ℝ} {D t b h Y s q σ : ℝ}
  {π : Measure ((V → ℝ) × (V → ℝ))} {g : (V → ℝ) → V → ℝ}

theorem move_le {L : Matrix (Option κ) (Option κ) ℝ}
    (p : Ready u v J s₀ d D t b h Y π) (hs : s ∈ Ioo 0 1)
    (hg : Gradient π (truncated h) s (2 * h) g) (γ : κ → Bool) (hσ : 0 < σ)
    (hL : Dissipative L q) (hq : 1 ≤ q)
    (hκ : Fintype.card (Option κ) ≤ 3 * Fintype.card R) :
    (∫ ω, square (displacement L s (Coordinate.field b d g) (encode b (fun p => d p.2) ω.1))
        ∂law (π.map (point s)) γ σ) ≤ charge * Fintype.card R * h ^ 2 * Y := by
  have hp := Split.plus_weight u v p.net.strength s₀ d
  have hn := Split.minus_weight u v p.net.strength s₀ d
  have := hp.prob p.box
  have := hn.prob p.box
  refine (integral_square_le γ hσ hL hq hg (p.cut.trans_le p.width) p.box.pos
    (hp.hasDensity p.box) (hn.hasDensity p.box) (Heat.regular_truncated p.cut)
    (Ioo_subset_Icc_self hs) p.opt.toIsPlan).trans ?_
  exact charge_move (Nat.cast_nonneg _) (by exact_mod_cast hκ) p.nonneg p.trial

theorem move_initial_le [Nonempty R] {L : Matrix (Option R) (Option R) ℝ}
    (p : Ready u v J s₀ d D t b h Y π) (hs : s ∈ Ioo 0 1)
    (hg : Gradient π (truncated h) s (2 * h) g) (hL : Dissipative L q) (hq : 1 ≤ q) :
    (∫ ω, square (displacement L s (Coordinate.field b d g) (encode b (fun p => d p.2) ω.1))
        ∂law (π.map (point s)) (Replica.initial R) 1) ≤
      charge * Fintype.card R * (1 : ℝ) ^ 2 * (Y + 0) := by
  rw [add_zero]
  refine (move_le p hs hg (Replica.initial R) one_pos hL hq (card_initial_le R)).trans ?_
  have := charge_nonneg
  have := p.nonneg
  have := p.cut
  have hh := p.width.trans p.upper
  gcongr

theorem move_increment_le {L : Matrix (Option (R ⊕ R)) (Option (R ⊕ R)) ℝ}
    (p : Ready u v J s₀ d D t b h Y π) (hs : s ∈ Ioo 0 1)
    (hg : Gradient π (truncated h) s (2 * h) g) (hσ : 0 < σ)
    (hL : Dissipative L q) (hq : 1 ≤ q) (hz : ∀ r : ℝ, L *ᵥ (fun _ => r) = 0) :
    (∫ ω, square (displacement L s (Coordinate.field b d g) (encode b (fun p => d p.2) ω.1))
        ∂law (π.map (point s)) (Replica.increment R) σ) ≤
      charge * Fintype.card R * σ ^ 2 * (Y +
        (weightedLoss π (clip b ∘ d) (truncated h) σ s +
          weightedLoss π (clip b ∘ d) (truncated h) (2 * σ) s) / σ ^ 2) := by
  have hp := Split.plus_weight u v p.net.strength s₀ d
  have hn := Split.minus_weight u v p.net.strength s₀ d
  have := hp.prob p.box
  have := hn.prob p.box
  refine (integral_square_increment_le hσ hL hq hz hg (p.cut.trans_le p.width) p.box.pos
    (Heat.regular_truncated p.cut).nonneg_bound (hp.hasDensity p.box) (hn.hasDensity p.box)
    (Ioo_subset_Icc_self hs) p.opt.toIsPlan).trans ?_
  apply charge_thermal (Nat.cast_nonneg _) p.nonneg _ hσ
  exact add_nonneg (Heat.predictionLoss_nonneg _ _ _ _) (Heat.predictionLoss_nonneg _ _ _ _)

theorem jac_le (p : Ready u v J s₀ d D t b h Y π) (hs : s ∈ Ioo 0 1)
    (hg : Gradient π (truncated h) s (2 * h) g) (γ : κ → Bool) (hσ : 0 < σ)
    (hκ : Fintype.card (Option κ) ≤ 3 * Fintype.card R) :
    (∫ ω, jacobianError (Coordinate.field b d g) (encode b (fun p => d p.2) ω.1)
        ∂law (π.map (point s)) γ σ) ≤
      charge * Fintype.card R * (Y + energy (truncated h) π s) := by
  have hp := Split.plus_weight u v p.net.strength s₀ d
  have hn := Split.minus_weight u v p.net.strength s₀ d
  have := hp.prob p.box
  have := hn.prob p.box
  refine (integral_jacobianError_le γ hσ hg (p.cut.trans_le p.width) p.box.pos
    (hp.hasDensity p.box) (hn.hasDensity p.box) (Heat.regular_truncated p.cut)
    (Ioo_subset_Icc_self hs) p.opt.toIsPlan p.regular).trans ?_
  exact charge_jac (Nat.cast_nonneg _) (by exact_mod_cast hκ) p.nonneg p.trial
    (energy_nonneg _ _ _) p.cut p.width

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Tangent
