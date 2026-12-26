module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Finish.Endpoint
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Finish.Fee
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Ready.Result
import Mathlib.Tactic.Linarith

/-! At any later node, a bound on the quarter-turn drop yields
the desired pair comparison with the complete finite-volume fee. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Finish

open MeasureTheory Four.Stream
open Regime (b C)
open Five.Closure (p)
open Leaf (Side)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : Graph N V E} {v : E → ℝ} {t : ℝ} {n : ℕ}

theorem terminal (r : Regime.Small G.β t) (hv : ∀ e, |v e| ≤ t) (hn : 0 < n)
    (hd : Fill.Degree G) (hc : Fintype.card E = 3 * Fintype.card V)
    (hr : ∀ e, Radial.Control G v (2*n) (Ito.size (b t) n) e)
    (l : ℕ) (ha : ∀ e, |2^l * v e| ≤ 1) {j : Fin (2*n)} (hj : j ∈ Ito.later n)
    (H : ℝ) (hdrop : Orbit.drop G (fun e => 2^l * v e) (b t) (Ready.law G v t n) j ≤ H) :
    4^l * Tilted.gain G v ≤
      (∫ ω, Real.log (Tilted.original G (fun e => 2^l * v e)
        (Rotation.world G (Real.pi/2) ω).1.1) ∂Ready.law G v t n) +
      (H + Ready.D G.β * Fintype.card V * t^2 +
        4^l * Pay.start N G.β t (Ito.time (b t) n j.val) (Fintype.card (Side E))) := by
  have he := after_drop r hv hn hd hc hr ha hj hdrop
  exact (Ready.bound r hv hn hd hr hj l).trans ((add_le_add_left he _).trans_eq (add_assoc _ _ _))

theorem pair (r : Regime.Small G.β t) (hv : ∀ e, |v e| ≤ t) (hn : 0 < n)
    (hd : Fill.Degree G) (hc : Fintype.card E = 3 * Fintype.card V)
    (hr : ∀ e, Radial.Control G v (2*n) (Ito.size (b t) n) e)
    (A : Five.Exchange.Cost N (6*G.β)) (net : Five.Network G.u G.v (fun _ => G.β) (6*G.β))
    (l : ℕ) (ha : ∀ e, |2^l * v e| ≤ 1) {j : Fin (2*n)} (hj : j ∈ Ito.later n)
    (H : ℝ) (hdrop : Orbit.drop G (fun e => 2^l * v e) (b t) (Ready.law G v t n) j ≤ H) :
    Exchange.Pair A G.u G.v (fun _ => G.β) v l t
      (p*H + Pay.fee A (Ready.D G.β) t (Ito.time (b t) n j.val)
        (Fintype.card V) (Fintype.card (Side E)) (Fintype.card E) l)
      G.c G.d G.a G.b := by
  have hb := terminal r hv hn hd hc hr l ha hj H hdrop
  have he := Return.pair (K := C G.β t ^ 2) (Ready.valid r hv hn) A net l r.pos
    (by linarith only [r.half]) hb
  exact le_trans he (add_le_add_right (fee r hv hn hr A l (Ito.time (b t) n j.val) H) _)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Finish
end
