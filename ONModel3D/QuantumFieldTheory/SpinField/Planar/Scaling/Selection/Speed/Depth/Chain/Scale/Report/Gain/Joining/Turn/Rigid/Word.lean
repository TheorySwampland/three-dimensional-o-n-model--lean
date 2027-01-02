module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Map
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Inward.Addition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Arm

/-! Moving the sphere and moving the underlying word are compatible. A colour sign belongs to the plain word and is independent of the placement radius. -/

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

theorem pattern_at (t : Flow.Pattern) (p : Spacing) (q : Flow.Sphere) :
    t.at p q = Placement.place q.1 q.2 (t.at p Frame.unit) := by
  refine Sigma.ext rfl (heq_of_eq (funext fun i => ?_))
  change Sum.inl (q.1 + q.2.val • t.point i,p*q.2,t.color i) =
    Sum.inl (q.2.val • ((0 : Point 2) + (1:ℝ) • t.point i) + q.1,_,t.color i)
  refine congrArg Sum.inl (Prod.ext ?_ (Prod.ext (Subtype.ext ?_) rfl))
  · rw [one_smul,zero_add,add_comm]
  change p.val * q.2.val = q.2.val * (p.val * 1)
  rw [mul_one,mul_comm]

theorem pattern_nodes (t : Flow.Pattern) (p : Spacing) (q : Flow.Sphere) :
    nodes (t.at p q) = (nodes (t.at p Frame.unit)).image (Place.act q) :=
  (congrArg nodes (pattern_at t p q)).trans (Place.nodes q _)

theorem pattern_sign (g : Group3) (t : Flow.Pattern) (p : Spacing) (q : Flow.Sphere) :
    polarity g.2 (t.at p q) = polarity g.2 (t.at p Frame.unit) := by
  rw [pattern_at,Inward.placed_sign]

theorem at_item (q : Flow.Sphere) (i : Item) :
    R.item (Place.act q i) = Place.act (R.sphere q) (Cube.item R.turn i) := by
  have h (x : Point 2) :
      R.point (q.2.val • x + q.1) = q.2.val • point_linear R.turn.1 x + R.point q.1 := by
    rw [point,point,map_add,map_smul,add_assoc]
  rcases i with ⟨x,p,c⟩|⟨x,p,n⟩
  · exact congrArg Sum.inl (Prod.ext (h x) rfl)
  exact congrArg Sum.inr (Prod.ext (h x) rfl)

theorem acted (q : Flow.Sphere) (S : Finset Item) :
    (S.image (Place.act q)).image R.item =
      (S.image (Cube.item R.turn)).image (Place.act (R.sphere q)) := by
  rw [image_image,image_image]
  exact image_congr fun i _ => R.at_item q i

theorem pattern_link (q : Flow.Sphere) {p : Spacing} {t t' : Flow.Pattern}
    (he : (nodes (t.at p Frame.unit)).image (Cube.item R.turn) = nodes (t'.at p Frame.unit)) :
    (nodes (t.at p q)).image R.item = nodes (t'.at p (R.sphere q)) := by
  rw [pattern_nodes,R.acted,he,← pattern_nodes]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid
end
