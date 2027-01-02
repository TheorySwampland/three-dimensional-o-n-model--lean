module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Origin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Arm

/-! At a physical point the shell word is the old remainder joined to a colourless marker chain and the same endpoint colour. This identity keeps the original list. -/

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
open Address (report atPoint atMark)
open Network.Flow.Mark.Tree (mem_nodes)
open Acceleration.Support (Fiber slide)
variable {δ : ℝ}
open Room (tag Margins)
open Transfer.Shell (word integrand location density)
variable {ℓ : ℕ} {a : Wide} {i₀ i₁ : Item} {x₀ : Point 2}

theorem color (hi : i₀.marks = 0) :
    (R.item i₀).color = R.turn.2.perm i₀.color := by
  cases i₀ with
  | inl i => rfl
  | inr i => exact (Nat.succ_ne_zero _ hi).elim

theorem husk (F : Frame κ) (T : Tuning κ) (w : Flow.Family) (n : ℕ)
    (hi : i₀.marks = 0) :
    R.family (F.husk T (Flow.root w i₀,n)) =
      F.husk T (Flow.root (R.family w) (R.item i₀),n) := by
  rw [Frame.husk,Frame.husk,R.join,R.join,R.ring]
  simp only [Flow.root,R.sift_root,R.center,R.scale_of,R.color hi]
  rfl

theorem husk_nodes (F : Frame κ) (T : Tuning κ) (n : ℕ)
    (hi : i₀.marks = 0) (he : (nodes w).image R.item = nodes v) :
    (nodes (F.husk T (Flow.root w i₀,n))).image R.item =
      nodes (F.husk T (Flow.root v (R.item i₀),n)) := by
  rw [← R.node_image,R.husk F T w n hi,Frame.husk,Frame.husk]
  simp only [Flow.root,nodes_join,sift_nodes,R.node_image,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid
end
