module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Mask
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.OriginMap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Weight

/-! After the actual graph price and the scalar mark multiplier are restored, the two masked tests have the same values on all equivalent carriers. -/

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

variable (hf : Fit F)

include e hx ht hf in
theorem left_net (c : ℝ) (z : Site) :
    Diamond.Natural F u r X (net c a (masked x f) z) := by
  intro w v hw hv he
  let p : Fiber F u r X := ⟨w,hw⟩
  let q : Fiber F u r X := ⟨v,hv⟩
  have he' := valid_same x z p q he
  rw [net,net,amount_eq hf hw.1 hv.1 he,paid,paid,dite_eq_left hw,dite_eq_left hv,
    masked_apply,masked_apply]
  by_cases hp : p ∈ valid (track (tag x) (z,p)).1
  · rw [ite_eq_left hp,ite_eq_left (he'.mp hp),
      Inward.left e hx ht (p := (z,p)) hp,Inward.left e hx ht (p := (z,q)) (he'.mp hp)]
    simp only [p,q,signs g hf hw.1,signs g hf hv.1,he]
  rw [ite_eq_right hp,ite_eq_right (mt he'.mpr hp),mul_zero,mul_zero]

include e hx ht hf in
theorem right_net (c : ℝ) (z : Site) :
    Diamond.Natural F u r Y (net c a (masked y h) z) := by
  intro w v hw hv he
  let p : Fiber F u r Y := ⟨w,hw⟩
  let q : Fiber F u r Y := ⟨v,hv⟩
  have he' := valid_same y z p q he
  rw [net,net,amount_eq hf hw.1 hv.1 he,paid,paid,dite_eq_left hw,dite_eq_left hv,
    masked_apply,masked_apply]
  by_cases hp : p ∈ valid (track (tag y) (z,p)).1
  · rw [ite_eq_left hp,ite_eq_left (he'.mp hp),
      Inward.right e hx ht (q := (z,p)) hp,Inward.right e hx ht (q := (z,q)) (he'.mp hp)]
    simp only [p,q,he]
  rw [ite_eq_right hp,ite_eq_right (mt he'.mpr hp),mul_zero,mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid
end
