module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Domain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Filter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Address.Reading

/-! Choosing the physical point as a root removes exactly the same old vertices under any rigid change of chart. The retained vertices keep their order. -/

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

theorem root_differs (i j : Item) : (R.item i,R.item j) ∈ Differs ↔ (i,j) ∈ Differs := by
  simp only [Differs,Set.mem_ofPred_eq,R.center,R.first]
  exact or_congr (not_congr R.injective.eq_iff) Iff.rfl

theorem sift_root (w : Flow.Family) (i : Item) :
    sift Differs (R.item i) (R.family w) = R.family (sift Differs i w) := by
  let kept (s : Finset (Fin w.1)) : Flow.Family :=
    ⟨s.card,fun j => R.item (w.2 (s.orderEmbOfFin rfl j))⟩
  exact congrArg kept (show (univ.filter fun j => (R.item i,R.item (w.2 j)) ∈ Differs) =
    (univ.filter fun j => (i,w.2 j) ∈ Differs) from filter_congr fun j _ => R.root_differs i _)

theorem socket_image (i : Item) : socket (R.item i) = R.sphere (socket i) :=
  Prod.ext (R.center _) (R.scale_of _)

theorem leg_item (hm : IsPoint w m) : leg (R.family w) m = R.item (leg w m) := by
  rw [leg,leg]
  exact R.slot_at (by rw [Nat.unpair_pair]; exact hm.1)

theorem leg_mem (hm : IsPoint w m) : leg w m ∈ nodes w :=
  mem_nodes.mpr ⟨⟨m,hm.1⟩,(Room.slot_eq w ⟨m,hm.1⟩ 0).symm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid
end
