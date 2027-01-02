module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Inward.Score
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Component.Amount
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Map

/-! Compare the locally admissible registration on every carrier with its true signed image. In particular an inadmissible term cannot be paired with an admissible one. -/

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
open Recovery.Letter.Restart.Symmetry (site)
open Acceleration.Start (Token tag chart)
open Acceleration.Support (Fiber Carrier)
open Precision.Seed (Bare valid measurable_valid)
open Precision.Seed.Bare (track)
open Turn.Seed (Match RowTest)
open Network.Flow.Mark.Tree (mem_nodes)
open Shield.Frontier.Letter.Activation.Route.Trace.Component
open MeasureTheory
variable {X Y : Finset Site} {u r c : ℝ} {a : Wide} {g : Group3}
    {x : Token F u r X} {y : Token F u r Y}
    {f : Table.Map (Site × Fiber F u r X)} {h : Table.Map (Site × Fiber F u r Y)}
    (e : X.image (site g.1) = Y) (hx : Match g x y) (ht : RowTest a g x y f h)
set_option maxHeartbeats 800000

theorem valid_of_image {U W : Finset Site} (e : X.image (site g.1) = Y)
    (hU : U.image (site g.1) = W)
    {p : Fiber F u r X} {q : Fiber F u r Y} (hp : p ∈ valid U)
    (hn : (nodes p.val).image (Cube.item g) = nodes q.val) : q ∈ valid W := by
  subst W
  have hv := Inward.carrier g hp.2
  refine ⟨(image_mono (site g.1) hp.1).trans e.subset,q.property.1,q.property.2.1,?_⟩
  intro i
  have hi : q.val.2 i ∈ nodes (Cube.family g p.val) := by
    rw [Cube.nodes,hn]
    exact mem_nodes.mpr ⟨_,rfl⟩
  obtain ⟨j,hj⟩ := mem_nodes.mp hi
  rw [← hj]
  exact hv.2.2 j

include e hx in
theorem valid_pairs {p : Site × Fiber F u r X} {q : Site × Fiber F u r Y}
    (hi : site g.1 p.1 = q.1) (hn : (nodes p.2.val).image (Cube.item g) = nodes q.2.val) :
    p.2 ∈ valid (track (tag x) p).1 ↔ q.2 ∈ valid (track (tag y) q).1 := by
  have he := Turn.Seed.tracked e hx hi
  refine ⟨fun hp => valid_of_image e he hp hn,
    fun hq => valid_of_image (Inward.inverse_set e) (Inward.inverse_set he) hq ?_⟩
  rw [← hn,image_image]
  simp [Function.comp_def,Cube.item_mul,Cube.item_one]

theorem valid_same (x : Token F u r X) (z : Site) (p q : Fiber F u r X)
    (hn : nodes p.val = nodes q.val) :
    p ∈ valid (track (tag x) (z,p)).1 ↔ q ∈ valid (track (tag x) (z,q)).1 := by
  have ht (S : Finset Site) : S.image (site (1 : Group3).1) = S := by simp
  have hi : Cube.item 1 = id := funext Cube.item_one
  have hm : Match 1 x x := ⟨ht _,by rw [hi,image_id]⟩
  exact valid_pairs (ht X) hm (p := (z,p)) (q := (z,q))
    (by simp) (by rw [hi,image_id,hn])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid
end
