module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Border.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.OriginMap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Displacement

/-! Match a marked chain at the same depth in two charts. The translated list keeps its order and the rotated list may use a different enumeration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Border

open Finset Network Network.Flow
open Network.Flow.Mark.Tree (nodes mem_nodes nodes_join)
open Network.Flow.Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3)
open Scaling.Selection.Letter.Period.Magnetic.Recovery.Full (polarity_join)
open Calibration.Symmetry
open Acceleration.Start
open Acceleration.Start.Transfer (Pair Values)
open Acceleration.Start.Transfer.Shell (Root)
open Acceleration.Support (Carrier Fiber)
open Shield.Frontier.Letter.Activation.Route.Trace.Component
open scoped Classical

variable {κ : Type} {F G : Frame κ} {T : Tuning κ}
    {X Y : Finset Site} {u r K : ℝ} {a : Wide}
    {R : Rigid} {γ : Group3} {p p' : Root} {w z : Flow.Family}
    {i j : Pair G} {W V P : Values}
set_option maxHeartbeats 950000

structure Match (R : Rigid) (G : Frame κ) (u r : ℝ) (X Y : Finset Site)
    (p p' : Root) : Prop where
  old : Carrier G u r X p.2.2
  new : Carrier G u r Y p'.2.2
  left : IsMark p.2.2 p.2.1
  right : IsMark p'.2.2 p'.2.1
  price : p'.1 = p.1
  family : (nodes p.2.2).image R.item = nodes p'.2.2
  sphere : Seam.sphere G p' = R.sphere (Seam.sphere G p)

open Occurrence (number)
theorem marked (hw : Carrier G u r X w) (hz : Carrier G u r Y z)
    (he : (nodes w).image R.item = nodes z)
    {x : Item} {k : ℕ} (hx : x ∈ nodes w) (hk : k < x.marks) (a : Wide) :
    Match R G u r X Y (a,number w x k,w) (a,number z (R.item x) k,z) := by
  have hy : R.item x ∈ nodes z := he ▸ mem_image_of_mem _ hx
  refine ⟨hw,hz,Occurrence.mark hx hk,Occurrence.mark hy (by rw [R.marks]; exact hk),
    rfl,he,?_⟩
  simp only [Seam.sphere,markSphere,Occurrence.slot_number hx,Occurrence.slot_number hy,
    Occurrence.level]
  exact Prod.ext (R.center _) (Subtype.ext (congrArg (· * G.ratio.val^k) (R.first _)))

theorem ordered (hw : Carrier G u r X w) (hz : Carrier G u r Y (R.family w))
    {m : ℕ} (hm : IsMark w m) (a : Wide) :
    Match R G u r X Y (a,m,w) (a,m,R.family w) :=
  ⟨hw,hz,hm,(R.isMark _ _).mpr hm,rfl,(R.node_image w).symm,R.at_sphere G.ratio hm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Border
end
