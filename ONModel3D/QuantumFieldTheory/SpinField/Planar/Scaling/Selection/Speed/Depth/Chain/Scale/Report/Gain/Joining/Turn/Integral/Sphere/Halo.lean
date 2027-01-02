module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Sphere.Domain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Sphere.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Tally.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Endpoint.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.OriginMap

/-! Apply the signed density comparison to each term of a true halo, then sum over its marked spheres. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Sphere

open Network Network.Flow
open QFTInfra.Foundation (Point radius)
open Network.Flow.Frame (unit)
open Room (Avoids Region)
open scoped Classical
variable {κ : Type} {F : Frame κ} {T : Tuning κ} {i j : Fin F.ends.count}
    {n : ℕ} {c b : Fin 2} {y : Point 2}
    (hp : Slot.Placement F (1/3)) (hf : Fit F) (ha : Room.Ample F T F.bound)

open Calibration.Symmetry
open Recovery.Letter.Restart.Symmetry (Group3)
open Rigid (turning turned_item turned_point)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
variable {o : F.Tables} {d : ℕ} {E : F.Quantity o (Frame.Place d)}
    {W : Flow.Family → ℝ} {g : Group3}

def Respects (T : Tuning κ) (E : F.Quantity o (Frame.Place d))
    (W : Flow.Family → ℝ) : Prop :=
  ∀ (R : Rigid) {w v : Flow.Family}, Room.Proper F w → Room.Proper F v →
    (nodes w).image R.item = nodes v → ∀ y, Room.Avoids F T w y → ∀ l,
      E.form W (w,F.around T.fine w y,l) =
        polarity R.turn.2 w * E.form W (v,F.around T.fine v (R.point y),l)

theorem origin (g : Group3) : (turning g).point 0 = 0 := by
  rw [turned_point,map_zero]

variable (he : E.weight = F.placed d) (hd : Respects T E W)
include hp hf ha hd

set_option maxHeartbeats 1300000 in
theorem halo (G : F.Quantity o ℕ) (hG : G.weight = Weight.one)
    (hn : (nodes (F.topWord i unit.2)).image (Cube.item g) = nodes (F.topWord j unit.2))
    (c : Fin 2) (l : Fin d) :
    (F.halo T E he G hG).form W (F.sample T i c,l) =
      polarity g.2 (F.topWord i unit.2) * g.2.sign c *
        (F.halo T E he G hG).form W (F.sample T j (g.2.perm c),l) := by
  apply Tally.halo E he ha G hG
  intro n
  have hi := inside hp hf ha i c n
  have hj := inside hp hf ha j (g.2.perm c) n
  have hk : (nodes (F.pointChain T i c n)).image (turning g).item =
      nodes (F.pointChain T j (g.2.perm c) n) := by
    rw [turned_item]
    exact Endpoint.point_nodes T c n hn
  rw [← Endpoint.point_sign g F T i c n]
  exact transfer E he (F.husk T) (F.measurable_husk T) (F.shells T) (F.measurableSet_shells T)
    (F.husk T) (F.measurable_husk T) (F.husk T) (F.measurable_husk T)
    (F.husk T) (F.measurable_husk T) (a := (F.sample T i c,n))
    (b := (F.sample T j (g.2.perm c),n)) l (turning g) (Endpoint.present F T i c n) hk hi hj
    (shell _ (origin g)) (fun _ h => inside_avoids hp hf ha h)
    (fun y hy => hd _ hi.proper hj.proper hk y hy l)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Sphere
end
