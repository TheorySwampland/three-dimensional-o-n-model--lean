module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Limited.Gauge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Limited.Neutral

/-! For one inner expression, sum all passive colors before taking the norm. The result is independent of the number of erased colors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel.Limited

open Finset Filter Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space point unit)
open Acceleration.Start (drop drop_point)
open Precision.Circuit.Board (RoomFor)
open Precision.Seed (Bare Mark)
open Joining.Translation.Reversal
open Joining.Translation.Reversal.Direct.Stack (Symmetric)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {u v r B C : ℝ} {X Y V : Finset Site}
    {η θ a : Wide} {n i j k l : ℕ} {h : RoomFor r u v u X Y V}
    {D : Bare F u r X η θ B} {E : Bare F u r V η θ C}
    {P : ℕ → N (Mark F u r X)} {Q : ℕ → N (Mark F u r V)} {S : Space F v r Y}
    (ha : η.val < a.val) (hb : a.val < θ.val)

set_option maxHeartbeats 1000000

open Route.Trace (enlarge measurable_enlarge)
variable {A : Type} [Fintype A]
    {μ : N (Mark F u r X)} {ν : A → N (Mark F u r V)} {s : A → Space F v r Y}

theorem fold (hc : ∀ y, Passive.Accord h a μ (s y) (ν y))
    (hs : ∑ y, s y = point a (unit F v r Y))
    {f : Table.Map (Fiber F u r V)} (hf : Symmetric a f) :
    (∑ y, N.eval _ (ν y) (mask X f)) =
      N.eval _ μ (mask X (N.pre (enlarge h.fst) (measurable_enlarge h.fst) f)) := by
  simp only [fun y => hc y _ (legal hf)]
  rw [← _root_.sum_apply,← map_sum,← map_sum,hs,neutral]

variable {Q₁ : A → ℕ → N (Mark F u r V)}

theorem fold_exit (hc : Passive.Compatible h D E) (hd : D.Natural) (he : E.Natural)
    (hp : ∀ y l, Passive.Accord h θ (P l) (s y) (Q₁ y l))
    (hs : ∑ y, s y = point θ (unit F v r Y)) {f : Table.Map (Fiber F u r V)}
    (hf : Symmetric a f) (l k i : ℕ) :
    (∑ y, N.eval _ (endpoint (tighten (marked E) ha hb) (Q₁ y) l k i) (mask X f)) =
      N.eval _ (endpoint (tighten (marked D) ha hb) P l k i)
        (mask X (N.pre (enlarge h.fst) (measurable_enlarge h.fst) f)) := by
  refine fold (fun y => gauge_exit ha hb hc hd he (hp y) l k i) ?_ hf
  rw [← map_sum,hs,drop_point]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel.Limited
end
