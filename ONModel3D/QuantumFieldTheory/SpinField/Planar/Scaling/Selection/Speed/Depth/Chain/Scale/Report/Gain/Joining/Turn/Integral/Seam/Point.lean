module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Arm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Endpoint.Point

/-! The stem, the contracted husk and the shell around an arbitrary magnetic point transform with their physical centers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam

open Finset Network Network.Flow
open Mark.Tree (nodes nodes_join)
open Mark.Orbit (polarity)
open Scaling.Selection.Letter.Period.Magnetic.Recovery.Full (polarity_join)
open Calibration.Symmetry
open Recovery.Letter.Restart.Symmetry (Group3)
open Acceleration.Start.Transfer (shoot)
open QFTInfra.Foundation (Point)
open scoped Classical

variable {κ : Type} {F : Frame κ} {w v : Flow.Family} {q : Flow.Sphere}
    {i j : Fin F.ends.count} (R : Rigid)

theorem leaf_move (q : Flow.Sphere) (c : Fin 2) :
    R.family (leaf (q,c)) = leaf (R.sphere q,R.turn.2.perm c) := rfl

theorem leaf_sign (g : Group3) (q : Flow.Sphere) (c : Fin 2) :
    polarity g.2 (leaf (q,c)) = g.2.sign c := by
  change (∏ _ : Fin 1, g.2.sign c) = _
  simp

theorem husk_move (F : Frame κ) (T : Tuning κ)
    (he : (nodes w).image R.item = nodes v) (q : Flow.Sphere) (c : Fin 2) (n : ℕ) :
    (nodes (F.husk T ((w,q,c),n))).image R.item =
      nodes (F.husk T ((v,R.sphere q,R.turn.2.perm c),n)) := by
  simp only [Frame.husk,nodes_join,image_union,he]
  rw [← R.node_image,R.ring,← R.node_image,leaf_move]
  rfl

theorem husk_sign (F : Frame κ) (T : Tuning κ) (g : Group3)
    (w : Flow.Family) (q : Flow.Sphere) (c : Fin 2) (n : ℕ) :
    polarity g.2 (F.husk T ((w,q,c),n)) = polarity g.2 w * g.2.sign c := by
  rw [Frame.husk,polarity_join,polarity_join,Rigid.ring_sign,one_mul,leaf_sign]

theorem stem_move (T : Tuning κ)
    (he : (nodes w).image R.item = nodes v) (q : Flow.Sphere) (c : Fin 2) (n : ℕ)
    (h : (nodes (F.lowWord i)).image (Cube.item R.turn) = nodes (F.lowWord j)) :
    (nodes (F.stem T i ((w,q,c),n))).image R.item =
      nodes (F.stem T j ((v,R.sphere q,R.turn.2.perm c),n)) := by
  change (nodes (join w (shoot F i (F.core T q) n))).image R.item =
    nodes (join v (shoot F j (F.core T (R.sphere q)) n))
  rw [nodes_join,nodes_join,image_union,he,R.shoot_nodes _ _ h]
  rfl

theorem stem_sign (F : Frame κ) (T : Tuning κ) (g : Group3) (i : Fin F.ends.count)
    (w : Flow.Family) (q : Flow.Sphere) (c : Fin 2) (n : ℕ) :
    polarity g.2 (F.stem T i ((w,q,c),n)) = polarity g.2 w * polarity g.2 (F.lowWord i) := by
  rw [Frame.stem,polarity_join]
  exact congrArg (polarity g.2 w * ·) (Rigid.shoot_sign g F i _ n)

theorem shell (F : Frame κ) (T : Tuning κ) (w v : Flow.Family)
    (q : Flow.Sphere) (c : Fin 2) (n : ℕ) (y : Point 2) :
    (((w,q,c),n),y) ∈ F.shells T ↔
    (((v,R.sphere q,R.turn.2.perm c),n),R.point y) ∈ F.shells T := by
  simp only [Frame.shells,Set.mem_ofPred_eq,Frame.pit,Rigid.sphere,R.gap]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam
end
