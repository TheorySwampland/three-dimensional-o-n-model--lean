module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Pay.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Ready.Mark
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Return.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Convert the expected number of marked edges into the last
term of the finite-volume payment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Finish

open MeasureTheory Four.Stream
open Regime (b)
open Five.Closure (p)
open Leaf (Side)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph N V E} {v : E → ℝ} {t : ℝ} {n : ℕ}

theorem fee (r : Regime.Small G.β t) (hv : ∀ e, |v e| ≤ t) (hn : 0 < n)
    (hr : ∀ e, Radial.Control G v (2*n) (Ito.size (b t) n) e)
    (A : Five.Exchange.Cost N (6*G.β)) (l : ℕ) (s H : ℝ) :
    p * (H + Ready.D G.β * Fintype.card V * t^2 +
        4^l * Pay.start N G.β t s (Fintype.card (Side E))) +
      Five.Transfer.extra A t * 2 * (∫ z, Reload.count z ∂Ready.joint G v t n) ≤
    p * H + Pay.fee A (Ready.D G.β) t s
      (Fintype.card V) (Fintype.card (Side E)) (Fintype.card E) l := by
  have hβ := G.pos
  have he := Return.extra_nonneg A (by positivity) r.pos (by linarith only [r.half])
  refine (add_le_add_right (mul_le_mul_of_nonneg_left (Ready.count r hv hn hr)
    (mul_nonneg he zero_le_two)) _).trans_eq ?_
  unfold Pay.fee
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Finish
end
