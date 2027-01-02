module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Splice.Leg

/-! Reassemble the measured coefficients of all preexisting legs on the two supports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice

open Network Network.Flow Network.Flow.Room MeasureTheory
open Acceleration.Start.Transfer
open Acceleration.Start.Transfer.RealArc (Rates)
open Acceleration.Start
open Finset
open scoped NNReal Classical

variable {κ : Type} {F G : Frame κ} {T : Tuning κ} {a₀ θ : Wide}
    {r u K c : ℝ} {o : F.Tables} {g : G.Tables}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    {e : Acceleration.Start.Local.Repricing F G c a₀ o g x y}
    {ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Nonempty κ] [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {d : ℕ} {W : Values} {s : F.Solvable ι T d o W}
    {hK : 0 ≤ K} {hc : 1 ≤ c} {v : ℝ → Fin d → ℝ}
    {b t : ℝ} {M : Rates} {m₁ : ℝ}

variable {I Z : Type} [Fintype I] [DecidableEq I] [Fintype Z]
    (A : Seam.Full e s hK hc v u r M m₁ t)
    (h : Ample G T K) (hs : Acceleration.Start.Contact.Setup G T u) (hb : Bulk.Size G u r b)
    (hw : a₀.val < θ.val)

variable {X V Y : Finset Site} {D : Set (Flow.Family × Network.Volume.Space)}
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Carrier)
open Precision.Seed (Bare Mark)
set_option maxHeartbeats 800000

open Filter
open Acceleration.Start.Local (region)
open Network.Flow.Mark.Tree (nodes)
open scoped Topology
variable {a : Wide} {ℓ : Filter ℝ} [ℓ.NeBot] {U : Finset Site}
  {P : Table.Map (Site × Fiber G u r X)} {Q : Table.Map (Site × Fiber G u r U)}
  {k δ : ℝ} {o' : Flow.Family} {D' : Set (Flow.Family × Network.Volume.Space)}
variable {i : Item} {w z : Flow.Family} {m l n : ℕ}
open Occurrence (position number)
open Address (report)
open Transfer.RealArc

variable {j : ℕ}
variable {s₀ r' : ℝ} {B C : Finset Site}
    (H : Splice.Stage G u r X U w z o' s₀ r' B C)
    (J : Splice.Test s₀ r' B C a o' P Q)
    (hS : Intrinsic.Sample e T t ℓ) (ha : a₀.val ≤ a.val)

open Contribution (old series)
variable {p : Flow.Family} {s₁ r₁ : ℝ} {B₁ C₁ : Finset Site}
    {R : Table.Map (Site × Fiber G u r Y)}
include h hs hS ha

theorem old_add (w : Fiber G u r X) (p : Fiber G u r Y) (z : Fiber G u r U)
    (H : Splice.Stage G u r X U w.val z.val p.val s₀ r' B C)
    (J : Splice.Test s₀ r' B C a p.val P Q)
    (H' : Splice.Stage G u r Y U p.val z.val w.val s₁ r₁ B₁ C₁)
    (J' : Splice.Test s₁ r₁ B₁ C₁ a w.val R Q) (δ : ℝ) (j : ℕ) :
    old A h hs hw δ a j Q z = old A h hs hw δ a j P w + old A h hs hw δ a j R p := by
  refine (series A h hs hw z Q δ ha j).unique
    (((series A h hs hw w P δ ha j).add (series A h hs hw p R δ ha j)).congr_fun fun n => ?_)
  rw [H.union,sum_union (H.frame.remote.disjoint hs.fit H.localCarrier)]
  exact congrArg₂ (· + ·)
    (sum_congr rfl fun i hi => row_eq A h hs H J hS ha hi n j)
    (sum_congr rfl fun i hi => row_eq A h hs H' J' hS ha hi n j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice
end
