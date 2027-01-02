module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Covariant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Legal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Intrinsic.Reprice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Place.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Value

/-! Apply the actual stationary scalar symmetry to all legal priced carriers. The two frames share the period, length and protection parameter. -/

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
variable {G : Frame κ} {R}
open Intrinsic (Aligned)
variable (ha : Aligned F G) (hi : Place.Invariant F W)

theorem shift_unit (z : Point 2) :
    Place.act (z,⟨1,one_pos⟩) = Placement.shift z := by
  funext a
  rw [Place.act,scale_one]

include ha hi in
theorem raw_same : Natural G u r X W := by
  intro w v hw hv he
  have hf := ha.reverse.carrier hw
  have hf' := ha.reverse.carrier hv
  apply hi Frame.unit w v ⟨hf.1,hf.2.1⟩ ⟨hf'.1,hf'.2.1⟩
  have hu : Place.act Frame.unit = id := by
    rw [Frame.unit,shift_unit]
    funext i
    cases i <;> simp [Placement.shift]
  rw [hu,image_id,he]

include ha hi in
theorem raw_turn (ht : Cube.Preserves F W) : Covariant R G u r X Y W W := by
  refine ⟨raw_same ha hi,raw_same ha hi,fun w v hw hv he => ?_⟩
  have hf := ha.reverse.carrier hw
  have hf' := ha.reverse.carrier hv
  rw [ht R.turn w hf.1 hf.2.1]
  refine congrArg (_ * ·) (hi (R.offset,⟨1,one_pos⟩) _ _ ⟨Cube.legal _ hf.1,
    Cube.tuned _ hf.2.1⟩ ⟨hf'.1,hf'.2.1⟩ ?_)
  rw [Cube.nodes,shift_unit,image_image]
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid
end
