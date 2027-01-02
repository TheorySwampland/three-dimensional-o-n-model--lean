module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Drift

/-! Translation changes neither the scalar mark multiplier nor the actual price. Pulling back the ordered tests therefore identifies the physical continuations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid

open Finset Network Network.Flow
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 point_linear)
open Calibration.Symmetry
open Scaling.Selection.Letter.Period.Magnetic
open scoped Classical
variable {κ : Type} {F : Frame κ} (R : Rigid) {w v : Flow.Family} {q : Flow.Sphere}
    {n m k : ℕ} {A B : ℝ}
open Room (tag)
open Scaling.Selection.Letter.Period.Magnetic.Initial
open Scaling.Selection.Letter.Period.Magnetic.Recovery.Full (polarity_join)
open Mark.Tree (nodes_join)
open Acceleration.Start.Transfer (shoot)
open Acceleration.Start
open Acceleration.Support (Carrier)
open Shield.Frontier.Letter.Activation.Route.Trace.Component
open Diamond (Gate Ready Natural)
open Network.Flow.Room (MarkAt)
variable {X Y : Finset Site} {u r : ℝ} {T : Tuning κ} {g : Gate F q}
open Transfer (Pair Values openValue)
variable {i j : Pair F} {W V P : Values}
    {d : Transfer.Vector F} {D : Transfer.Dual F}
open Transfer.Bulk (domain display mass ball site_input Size)
open Acceleration.Start.Local (region)
open Network.Volume (Space)
open Recovery.Letter.Restart.Symmetry (site)
open Stress.Fixed.Construction.Mesh.Root (embed)
open MeasureTheory
variable {y y' : Space} {b K : ℝ}
set_option maxHeartbeats 700000
open Room (bottom socket)
open Contact (leg entry)
open Address (atPoint atMark)
open Network.Flow.Mark.Tree (mem_nodes)
open Acceleration.Support (Fiber slide)
variable {δ : ℝ}
open Acceleration
open Scaling.Selection.Letter.Period.Magnetic.Placement (translate_price)
theorem amount_shift (c : ℝ) (z : Point 2) (w : Flow.Family) :
    Transfer.amount c ((displacement z).family w) = Transfer.amount c w := by
  unfold Transfer.amount
  exact congrArg (c ^ ·) (sum_congr rfl fun i _ => (displacement z).marks (w.2 i))

theorem shift_net {z : Site} (hz : Register.shift z X = Y)
    (c : ℝ) (a : Wide) (f : Table.Map (Site × Fiber F u r X))
    (f' : Table.Map (Site × Fiber F u r Y)) {i j : Site}
    (he : ∀ w, f (i,w) = f' (j,slide hz w)) :
    InOrder (r • embed z) F u r X (net c a f i) (net c a f' j) := by
  intro w hw
  let p : Fiber F u r X := ⟨w,hw⟩
  have hp : Carrier F u r Y (Placement.translate (r • embed z) w) := (slide hz p).property
  rw [net,net,amount_shift,shifted_family,paid,paid,dite_eq_left hw,dite_eq_left hp,
    translate_price,he]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid
end
