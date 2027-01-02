module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Word

/-! The bottom template retains its full word and the crown has no magnetic sign. Moving along any number of marked spheres therefore costs exactly the original low-word sign. -/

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

theorem ring (q : Flow.Sphere) (n : ℕ) :
    R.family (Flow.ring q n) = Flow.ring (R.sphere q) n := by
  cases n with
  | zero => exact Sigma.ext rfl (heq_of_eq (funext fun i => Fin.elim0 i))
  | succ n => rfl

theorem ring_sign (g : Group3) (q : Flow.Sphere) (n : ℕ) :
    polarity g.2 (Flow.ring q n) = 1 := by
  refine prod_eq_one fun j _ => ?_
  cases n with
  | zero => exact Fin.elim0 j
  | succ n => rfl

theorem shoot_sign (g : Group3) (F : Frame κ) (i : Fin F.ends.count)
    (q : Flow.Sphere) (n : ℕ) :
    polarity g.2 (shoot F i q n) = polarity g.2 (F.lowWord i) := by
  rw [shoot,Room.arm_eq,polarity_join,ring_sign,one_mul,pattern_sign]
  rfl

theorem shoot_nodes (q : Flow.Sphere) (n : ℕ) {i j : Fin F.ends.count}
    (he : (nodes (F.lowWord i)).image (Cube.item R.turn) = nodes (F.lowWord j)) :
    (nodes (shoot F i q n)).image R.item = nodes (shoot F j (R.sphere q) n) := by
  rw [shoot,shoot,Room.arm_eq,Room.arm_eq,nodes_join,nodes_join,image_union,
    ← R.node_image,R.ring,R.pattern_link (Room.bottom F.ratio q (n+1))
      (p := F.ends.unit) (t := F.ends.inner i) (t' := F.ends.inner j) he]
  rfl

theorem shoot_same (q : Flow.Sphere) (n : ℕ) {i j : Fin F.ends.count}
    (he : nodes (F.lowWord i) = nodes (F.lowWord j)) :
    nodes (shoot F i q n) = nodes (shoot F j q n) := by
  rw [shoot,shoot,Room.arm_eq,Room.arm_eq,nodes_join,nodes_join,
    pattern_nodes,pattern_nodes (F.ends.inner j)]
  change nodes _ ∪ (nodes (F.lowWord i)).image (Place.act (Room.bottom F.ratio q (n+1))) =
    nodes _ ∪ (nodes (F.lowWord j)).image (Place.act (Room.bottom F.ratio q (n+1)))
  rw [he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid
end
