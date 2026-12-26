module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Payment.Fee
import Mathlib.Tactic

/-! Final quarter-turn payment for centerstep/move.md. The error constant
depends only on the fixed parameters. All volumes, gains, observation
times and allowed scale indices use the same small-parameter range. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Payment

open Filter
open scoped Topology
open Five.Closure (p slack scale)
open Five.Exchange (Cost)

theorem bound {N : ℕ+} {β D W P : ℝ} (hβ : 0 < β) (hD : 0 ≤ D) (hW : 0 ≤ W)
    (hP : 0 ≤ P) (A : Cost N (6*β)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, Regime.Small β t →
      ∀ (n S M g g' g'' s : ℝ) (l : ℕ), 0 ≤ n → S = 6*n → M = 3*n →
        0 ≤ g → g ≤ g' → g' ≤ g'' → s ∈ Ito.slab (Regime.b t) → scale l t ≤ 1 →
        p * Pay.turn β D W P t n S g g' + Pay.fee A D t s n S M l ≤
          slack*g'' + K*t^Closure.power*n := by
  refine ⟨turnPrice D W P + feePrice A D,
    add_pos (turnPrice_pos hD hW hP) (feePrice_pos hβ hD A),?_⟩
  filter_upwards [eventual_coefficient β P] with t he h n S M g g' g'' s l hn hS hM hg hg' hg'' hs hl
  subst S M
  obtain ⟨hd,hr,hc⟩ := he
  exact (add_le_add (turn_le h hD hW hP hd hr hc hn hg hg' hg'')
    (fee_le hβ h A hD hn hs hl)).trans_eq (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Payment
end
