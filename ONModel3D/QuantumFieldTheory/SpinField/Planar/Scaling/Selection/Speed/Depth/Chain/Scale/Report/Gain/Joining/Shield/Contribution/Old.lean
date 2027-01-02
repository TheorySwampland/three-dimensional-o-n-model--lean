module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Contribution.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Contribution.Link
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Contribution.Suppress

/-! Split the contribution at every old site in a single pass, either silencing the passive part or summing both active parts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Contribution

open Network Network.Flow Network.Flow.Room MeasureTheory
open Acceleration.Start.Transfer
open Acceleration.Start.Transfer.RealArc (Stage Rates)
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

variable (hS : Intrinsic.Sample e T t ℓ) (ha : a₀.val ≤ a.val)
include h hs hS ha

theorem single (δ : ℝ) (H : Match δ a o' k P Q)
    (w : Fiber G u r X) (z : Fiber G u r U) (he : nodes z.val = nodes w.val ∪ nodes o')
    (hz : ∀ i ∈ nodes o', ∀ y, Q (Address.report G u δ r U i,y) = 0) (j : ℕ) :
    old A h hs hw δ a j Q z = k * old A h hs hw δ a j P w := by
  refine (series A h hs hw z Q δ ha j).unique
    (((series A h hs hw w P δ ha j).mul_left k).congr_fun fun n => ?_)
  rw [he,sum_union (H.remote.disjoint hs.fit w.property),
    sum_eq_zero (s := nodes o') (fun i hi => row_zero A (hz i hi) n j),add_zero,mul_sum]
  exact sum_congr rfl fun i hi => (row_link A h hs H w.property z.property he hS ha hi n j)

theorem pair (δ : ℝ) {k' : ℝ} {R : Table.Map (Site × Fiber G u r Y)}
    (w : Fiber G u r X) (v' : Fiber G u r Y) (z : Fiber G u r U)
    (H : Match δ a v'.val k P Q) (H' : Match δ a w.val k' R Q)
    (he : nodes z.val = nodes w.val ∪ nodes v'.val) (j : ℕ) :
    old A h hs hw δ a j Q z = k * old A h hs hw δ a j P w + k' * old A h hs hw δ a j R v' := by
  have he' := he.trans (union_comm _ _)
  have h₁ := (series A h hs hw w P δ ha j).mul_left k
  have h₂ := (series A h hs hw v' R δ ha j).mul_left k'
  refine (series A h hs hw z Q δ ha j).unique
    ((h₁.add h₂).congr_fun fun n => ?_)
  rw [he,sum_union (H.remote.disjoint hs.fit w.property),mul_sum,mul_sum]
  exact congrArg₂ (· + ·)
    (sum_congr rfl fun i hi => (row_link A h hs H w.property z.property he hS ha hi n j))
    (sum_congr rfl fun i hi => (row_link A h hs H' v'.property z.property he' hS ha hi n j))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Contribution
end
