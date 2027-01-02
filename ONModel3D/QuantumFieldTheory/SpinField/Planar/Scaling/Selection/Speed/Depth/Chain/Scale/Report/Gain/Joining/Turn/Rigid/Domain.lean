module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Map
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Volume.Cap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Diamond.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Display

/-! A rigid image preserves exactly the set of physical points and every forbidden ball. The domain of the derivative is therefore unchanged. -/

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

theorem points_image (he : (nodes w).image R.item = nodes v) :
    (points w).image R.item = points v := by
  ext i
  simp only [points,mem_filter,mem_image,← he]
  constructor
  · rintro ⟨j,⟨hj,hj'⟩,rfl⟩
    exact ⟨⟨_,hj,rfl⟩,(R.marks _).trans hj'⟩
  rintro ⟨⟨j,hj,rfl⟩,hj'⟩
  exact ⟨j,⟨hj,(R.marks _).symm.trans hj'⟩,rfl⟩

theorem scale_of (i : Item) : (R.item i).scaleOf = i.scaleOf :=
  Subtype.ext (R.first i)

theorem volume_domain (F : Frame κ) (T : Tuning κ)
    (he : (nodes w).image R.item = nodes v)
    (hy : WithLp.ofLp y' = R.point (WithLp.ofLp y)) :
    (w,y) ∈ domain F T ↔ (v,y') ∈ domain F T := by
  rw [Region.domain_iff,Region.domain_iff,← R.points_image he,Finset.forall_mem_image]
  refine forall_congr' fun i => forall_congr' fun _ => ?_
  rw [hy,R.center,R.scale_of,R.gap]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid
end
