module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Arm

/-! A pure translation keeps the full order of each template and of the inserted arm. This stronger correspondence works for arbitrary final tests. -/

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
open Recovery.Letter.Restart.Symmetry (point_linear_apply)
variable (z : Point 2)

def displacement (z : Point 2) : Rigid := ⟨1,z⟩

theorem position (x : Point 2) : (displacement z).point x = x + z := by
  rw [point,displacement,point_linear_apply,Prod.fst_one,map_one]
  rfl

theorem shifted_item (i : Item) : (displacement z).item i = Placement.shift z i := by
  rw [item,displacement,Cube.item_one]

theorem shifted_family (w : Flow.Family) :
    (displacement z).family w = Placement.translate z w := by
  refine Sigma.ext rfl (heq_of_eq (funext fun i => ?_))
  exact shifted_item z (w.2 i)

theorem shifted_pattern (p : Spacing) (t : Flow.Pattern) (q : Flow.Sphere) :
    (displacement z).family (t.at p q) = t.at p ((displacement z).sphere q) := by
  rw [shifted_family]
  refine Sigma.ext rfl (heq_of_eq (funext fun i => ?_))
  change Sum.inl (q.1 + q.2.val • t.point i + z,_,t.color i) =
    Sum.inl ((displacement z).point q.1 + q.2.val • t.point i,p*q.2,t.color i)
  rw [position,add_right_comm]

theorem shifted_shoot (i : Fin F.ends.count) (q : Flow.Sphere) (n : ℕ) :
    (displacement z).family (shoot F i q n) =
      shoot F i ((displacement z).sphere q) n := by
  rw [shoot,shoot,Room.arm_eq,Room.arm_eq,join,ring,shifted_pattern]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid
end
