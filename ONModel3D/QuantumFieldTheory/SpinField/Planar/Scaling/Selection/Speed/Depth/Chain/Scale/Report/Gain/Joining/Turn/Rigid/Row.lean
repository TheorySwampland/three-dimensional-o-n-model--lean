module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Covariant

/-! Obtain full signed correspondence of the actual scalar continuation tests for every currently addressed vertex. -/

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

include e hx ht in
theorem row_net (hf : Fit F) (c : ℝ) (z : Site) :
    Covariant (turning g) F u r X Y (net c a (masked x f) z)
      (net c a (masked y h) (site g.1 z)) := by
  refine ⟨left_net e hx ht hf c z,right_net e hx ht hf c _,?_⟩
  intro w v hw hv hn
  rw [turned_item] at hn
  let p : Fiber F u r X := ⟨w,hw⟩
  let q : Fiber F u r Y := ⟨v,hv⟩
  have he' := valid_pairs e hx (p := (z,p)) (q := (site g.1 z,q)) rfl hn
  rw [net,net,amount_match hf hw.1 hv.1 hn,paid,paid,dite_eq_left hw,dite_eq_left hv,
    masked_apply,masked_apply]
  by_cases hp : p ∈ valid (track (tag x) (z,p)).1
  · rw [ite_eq_left hp,ite_eq_left (he'.mp hp),
      ht (z,p) (site g.1 z,q) hp (he'.mp hp) rfl hn,mul_div_assoc]
    rfl
  rw [ite_eq_right hp,ite_eq_right (mt he'.mpr hp),mul_zero,mul_zero,zero_div,mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid
end
