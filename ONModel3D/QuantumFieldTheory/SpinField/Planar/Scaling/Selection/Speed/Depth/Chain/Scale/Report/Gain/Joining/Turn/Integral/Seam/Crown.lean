module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Arm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Enclosure

/-! Move the outer word beyond an arbitrary shell without changing the order of the marked ring. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam

open Finset Network Network.Flow
open Mark.Tree (nodes nodes_join)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3)
open Scaling.Selection.Letter.Period.Magnetic.Recovery.Full (polarity_join)
open Calibration.Symmetry
open scoped Classical

variable {κ : Type} {F : Frame κ} {i j : Fin F.ends.count}
    (R : Rigid) (w v : Flow.Family) (q : Flow.Sphere) (n : ℕ)

theorem crown_move
    (h : (nodes (F.topWord i Frame.unit.2)).image (Cube.item R.turn) =
      nodes (F.topWord j Frame.unit.2)) :
    (nodes (F.crown i ((w,q),n))).image R.item =
      nodes (F.crown j ((v,R.sphere q),n)) := by
  simp only [Frame.crown,reachOut,nodes_join,image_union]
  rw [← R.node_image,R.ring,
    R.pattern_link _ (p := F.ends.unit) (t := F.ends.outer i) (t' := F.ends.outer j) h]
  rfl

theorem crown_sign (F : Frame κ) (g : Group3) (i : Fin F.ends.count)
    (w : Flow.Family) (q : Flow.Sphere) (n : ℕ) :
    polarity g.2 (F.crown i ((w,q),n)) = polarity g.2 (F.topWord i Frame.unit.2) := by
  rw [Frame.crown,reachOut,polarity_join,Rigid.ring_sign,one_mul,Rigid.pattern_sign]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam
end
