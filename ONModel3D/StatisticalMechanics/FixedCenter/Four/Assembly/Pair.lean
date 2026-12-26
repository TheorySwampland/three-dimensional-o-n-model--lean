module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Assembly.Average

/-! An error estimate for a finite graph before absorbing the small coefficient of the doubled pressure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Assembly

open MeasureTheory Filter PhaseDiagram Four.Stream
open Regime (C b R)
open Five.Closure (scale slack p)
open Five.Exchange (Cost)
open Leaf (Side)
open scoped Topology

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : Graph N V E} {u v : E → ℝ} {t W β : ℝ} {n l : ℕ}

theorem pair [Nonempty V] (r : Regime.Small G.β t) (hd : Fill.Degree G)
    (hc : Fintype.card E = 3 * Fintype.card V)
    (hv : ∀ e, |v e| ≤ t) (hl : scale l t ≤ 1) (hw : Word.Ready G t W)
    (hr : Controls G v) (A : Cost N (6*G.β)) (net : Five.Network G.u G.v (fun _ => G.β) (6*G.β)) :
    ∃ s ∈ Ito.slab (b t), Exchange.Pair A G.u G.v (fun _ => G.β) v l t
      (p * Pay.turn G.β (Ready.D G.β) W (Spot.constant N G.β) t
        (Fintype.card V) (Fintype.card (Side E))
        (Tilted.gain G (fun e => 2^l * v e)) (Tilted.gain G (fun e => 2*(2^l * v e))) +
       Pay.fee A (Ready.D G.β) t s (Fintype.card V) (Fintype.card (Side E)) (Fintype.card E) l)
      G.c G.d G.a G.b := by
  have ha := average (u := fun e => 2^l * v e) r hd hv (Final.abs_double hv hl) hw
  obtain ⟨n,hn,h⟩ := ((eventually_gt_atTop 0).and ha).exists
  have hi := hr.mesh r hn
  obtain ⟨j,hj,hdrop⟩ := h hn (Ready.entropy r hv hn hd hc hi)
  exact ⟨_,(Ito.time_mem r.time hn hj).1,
    Finish.pair r hv hn hd hc hi A net l (Final.abs_single hv hl) hj _ hdrop⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Assembly
end
