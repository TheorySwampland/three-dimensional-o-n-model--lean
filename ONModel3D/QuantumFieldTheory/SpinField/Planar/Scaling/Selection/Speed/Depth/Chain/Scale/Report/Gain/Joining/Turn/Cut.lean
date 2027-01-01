module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Add
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Lag.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Grid

/-! A contracted local graph keeps its unordered test identities under any of the admissible placements. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn


open Network Network.Flow
open Slot (Local Mass)
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 site)
open Acceleration
open Calibration.Symmetry
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r : ℝ} {X Y : Finset Site}
    {η : Wide} {g : Group3}

open Lag (Cut Collar)
open Slot (Room scale)
open Letter.Period.Magnetic.Placement (shift)
open Letter.Period.Magnetic.Packing (Grid)
open Recovery.Letter.Restart.Symmetry (digit point_linear)
variable {γ δ : ℝ} {a l : ℕ} (h : Room F u η γ) (c : Cut F u a)
    (w : Collar F u r δ a)

theorem cut_tested {L : Mass F u →L[ℝ] ℝ} (hL : Tested L) :
    Tested (L.comp (c.push h)) := by
  obtain ⟨T,hT⟩ := hL
  exact ⟨N.pull c.label (c.ratio η) c.measurable (c.measurable_ratio η)
    (Lag.priceFactor_pos F η a).le (c.ratio_bound h) T,fun _ => hT _⟩

theorem cut_nodes (x : Local F u) :
    nodes (c.label x).val = (nodes x.val).image (Letter.Period.Magnetic.Placement.shift c.z ∘ Item.scale (scale F a)) := by
  rw [nodes,nodes,Finset.image_image]
  rfl

theorem Same.place {x y : Mass F u} (hx : Same η x y) :
    Same η (c.push h x) (c.push h y) := by
  intro L ht hp
  refine hx (L.comp (c.push h)) (cut_tested h c ht) ?_
  intro i j he
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,c.point,c.point]
  apply hp
  rw [cut_nodes,cut_nodes,he]

theorem cut_sign (g : Group3) (x : Local F u) :
    polarity g.2 (c.label x).val = polarity g.2 x.val := by
  refine Finset.prod_congr rfl fun i _ => ?_
  let f (z : Item) := if z.marks = 0 then g.2.sign z.pin.2.2 else 1
  change f (Letter.Period.Magnetic.Placement.shift c.z (Item.scale (scale F a) (x.val.2 i))) = f (x.val.2 i)
  cases x.val.2 i <;> rfl

theorem cut_turn (d : Cut F u a) (hd : point_linear g.1 c.z = d.z) (x : Local F u) :
    Cube.turn g (c.label x) = d.label (Cube.turn g x) := by
  refine Subtype.ext (Sigma.ext rfl (heq_of_eq (funext fun i => ?_)))
  change Cube.item g (Letter.Period.Magnetic.Placement.shift c.z (Item.scale (scale F a) (x.val.2 i))) =
    Letter.Period.Magnetic.Placement.shift d.z (Item.scale (scale F a) (Cube.item g (x.val.2 i)))
  have he (p : QFTInfra.Foundation.Point 2) :
      point_linear g.1 ((scale F a).val • p + c.z) =
        (scale F a).val • point_linear g.1 p + d.z := by
    rw [map_add,map_smul,hd]
  rcases x.val.2 i with ⟨y,b,j⟩|⟨y,b,j⟩
  · exact congrArg Sum.inl (Prod.ext (he y) rfl)
  exact congrArg Sum.inr (Prod.ext (he y) rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn
end
