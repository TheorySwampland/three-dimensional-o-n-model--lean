module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Inward.Cap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Commute

/-! Represent the entire newly attached arm as a function of the
unordered set of low-word items. Its ring is fixed by the rotation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Inward

open Finset
open scoped Classical

open Network Network.Flow MeasureTheory
open Letter.Period.Magnetic (N)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open QFTInfra.Foundation (Point)
open Network.Volume (Space)
open Recovery.Letter.Restart.Symmetry (Group3 Signed site point_linear point_linear_apply)
open Calibration.Symmetry
open Acceleration.Support (Fiber)
open Acceleration.Start.Local (region region_measurable)
open Stress.Fixed.Construction.Mesh.Root (nearest)
open scoped Classical

variable {κ : Type} {F : Frame κ} {X Y : Finset Site} {g : Group3}
    {u r U T b : ℝ} {η θ : Wide}

open Critical (Spacing)
open Acceleration.Start.Local (tone added branch vacant)
open Letter.Period.Magnetic.Initial.Place (act)
open Letter.Period.Magnetic.Placement (place)
open Letter.Period.Magnetic.Recovery.Full (polarity_join)
open Mark.Tree (nodes_join nodes_scale)
open Slot (scale shrinkBy)

def picture (F : Frame κ) (n : ℕ) (z : Space) (a : Spacing) (S : Finset Item) :=
  (nodes (Cube.old F n) ∪ S.image (Item.scale (scale F (n+1)))).image
    (act (WithLp.ofLp z,a))

theorem branch_picture (F : Frame κ) (n : ℕ) (z : Space) (a : Spacing) (i : Fin F.ends.count) :
    nodes (branch F i (WithLp.ofLp z) a n) = picture F n z a (nodes (F.lowWord i)) := by
  rw [branch,show nodes (place _ _ _) = _ from
    Letter.Period.Magnetic.Initial.Place.nodes (WithLp.ofLp z,a) (Slot.arm F n (F.lowWord i)),
    Slot.arm,nodes_join,nodes_scale]
  rfl

theorem act_turn (g : Group3) (z : Space) (a : Spacing) (i : Item) :
    Cube.item g (act (WithLp.ofLp z,a) i) =
      act (WithLp.ofLp (Cube.spin g.1 z),a) (Cube.item g i) := by
  have he (y : Point 2) : point_linear g.1 (a.val • y + WithLp.ofLp z) =
      a.val • point_linear g.1 y + WithLp.ofLp (Cube.spin g.1 z) := by
    rw [map_add,map_smul]
    rfl
  rcases i with ⟨y,p,c⟩|⟨y,p,c⟩
  · exact congrArg Sum.inl (Prod.ext (he y) rfl)
  exact congrArg Sum.inr (Prod.ext (he y) rfl)

theorem scale_turn (g : Group3) (a : Spacing) (i : Item) :
    Cube.item g (Item.scale a i) = Item.scale a (Cube.item g i) := by
  cases i <;> simp only [Cube.item,Item.scale,Sum.map_inl,Sum.map_inr,map_smul]

theorem picture_turn (g : Group3) (F : Frame κ) (n : ℕ) (z : Space) (a : Spacing)
    (S : Finset Item) :
    (picture F n z a S).image (Cube.item g) =
      picture F n (Cube.spin g.1 z) a (S.image (Cube.item g)) := by
  have ho : (nodes (Cube.old F n)).image (Cube.item g) = nodes (Cube.old F n) := by
    rw [← Cube.nodes,Cube.ring_fix]
  have aux (P : Finset Item) (f f' : Item → Item)
      (h : ∀ i, Cube.item g (f i) = f' (Cube.item g i)) :
      (P.image f).image (Cube.item g) = (P.image (Cube.item g)).image f' := by
    rw [image_image,image_image]
    exact image_congr fun i _ => h i
  rw [picture,picture,aux _ _ _ (act_turn g z a),image_union,ho,aux _ _ _ (scale_turn g _)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Inward
end
