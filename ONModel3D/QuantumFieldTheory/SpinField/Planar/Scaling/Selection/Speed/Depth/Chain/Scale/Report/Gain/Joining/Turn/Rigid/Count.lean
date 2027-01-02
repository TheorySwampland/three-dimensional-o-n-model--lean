module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Drift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Ball

/-! The drift rotates over the actual set of magnetic points, with the input polarity restored exactly once. -/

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
variable {a : Wide} {J J' : Site → Values}
    {x : Fiber F u r X} {y₀ : Fiber F u r Y} {g₀ : Group3}
    (hf : Fit F) (he : (nodes x.val).image (Cube.item g₀) = nodes y₀.val)
    (hJ : ∀ i ∈ nodes x.val, Covariant (turning g₀) F u r X Y
      (J (Address.report F u δ r X i)) (J' (Address.report F u δ r Y (Cube.item g₀ i))))

include hf he hJ in
theorem turn_drift :
    Address.driftAt δ x J = polarity g₀.2 x.val * Address.driftAt δ y₀ J' := by
  have he₀ : (points x.val).image (Cube.item g₀) = points y₀.val := by
    have hh := (turning g₀).points_image (w := x.val) (v := y₀.val)
      (by rw [turned_item,he])
    rwa [turned_item] at hh
  rw [point_drift hf,point_drift hf,← he₀,sum_image (Cube.injective g₀).injOn,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  exact (hJ i (mem_filter.mp hi).1).read _ _ x.property y₀.property
    (by rw [turned_item,he])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid
end
