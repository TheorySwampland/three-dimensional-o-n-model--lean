module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Record.Disclosure

/-! For each report route, realize its finite source by the
full logarithmic record in reverse disclosure order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

open Filter Finset Reference
open UniqueCFT.Report (Law)
open Carrier.Balance
open Real (log)
open scoped Classical Topology

namespace History

variable {X Y F C U A : Type} {V : Finset Site}

variable [Fintype F] [Fintype U]

def Matches (l : List (Stage (F × U))) (K : F → Law U) (G : Book F U) : Prop :=
  ∀ (V : Finset Site) (μ : Schedule) (p : Law (↥V → F)) (v : ↥V) (x : ↥V → F × U),
    score μ l p K v x = μ.change V v.val (G V p x V)

open Carrier.Tier (Route)

variable [Nonempty F] [MeasurableSpace F] [MeasurableSingletonClass F]
    [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {K : F → Law U} {b : U → A} {r : Route A F} {G : Book F U}
    {l : List (Stage (F × U))}

theorem records (t : Track A r K b G) :
    ∃ l : List (Stage (F × U)), Disclosure (b ∘ Prod.snd) l ∧ Matches l K G := by
  induction t with
  | @last F _ _ _ _ K =>
    refine ⟨[first F A],last F A,?_⟩
    intro V μ p v x
    rw [score,fee,fee,add_zero,exchange_stage]
  | @next F C U _ _ _ _ _ _ _ _ _ _ _ _ K r J b G _ ih =>
    obtain ⟨l,hd,hs⟩ := ih
    refine ⟨prior F l,hd.prior F,?_⟩
    intro V μ p v x
    rw [score_prior,prepend_change,hs V μ (p.bind (batch K)) v (Prod.snd ∘ x)]

theorem Matches.source (h : Matches l K G) (t : Track A r K b G) (μ : Schedule)
    (p : Law (↥V → F)) (q : Law (↥V → A)) (v : ↥V) (y : ↥V → A) :
    poster (tape p K) q (lastWord b) (score μ l p K v) y =
      routeSource μ v.val q r p y := by
  rw [show score μ l p K v = _ from funext (h V μ p v)]
  exact t.conditioned μ v.val p q y

end History

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
