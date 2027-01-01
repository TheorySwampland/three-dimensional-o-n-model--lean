module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Restore
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Location

/-! The ambient law still measures the packet at width u. Legality against
its exterior only requires the smaller actual radius of the recentered packet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Narrow

open Finset Network Network.Flow Acceleration
open Letter.Period.Magnetic
open Initial.Place (Invariant act)
open Slot (Mass Room point scale Local)
open Mark.Tree (nodes nodes_join nodes_scale)
open Symmetry.Cube (probe delayed)
open scoped Classical

variable {κ : Type} {F : Frame κ} {η : Wide} {u v r δ γ : ℝ}
    (l : Length F u r δ) (h : Room F u η γ) (o : F.Tables)
    {O : Family} (hi : Invariant F (Flow.value F.cost F.period_pos o η.width))

include hi in
theorem permutes (hO : Symmetry.Cube.Cover F v O) (hv : v ≤ u) (x : Local F v) (y : Local F u)
    (he : nodes x.val = nodes y.val) :
    probe h o O (point η (enlarge hv x)) = probe h o O (point η y) := by
  have hy : Slot.ValidLocal F v y.val := by
    refine ⟨y.property.1,y.property.2.1,fun i => ?_⟩
    have hm : y.val.2 i ∈ nodes x.val := he.symm ▸ Mark.Tree.mem_nodes.mpr ⟨i,rfl⟩
    obtain ⟨j,hj⟩ := Mark.Tree.mem_nodes.mp hm
    rw [← hj]
    exact x.property.2.2 j
  rw [probe,Slot.pairing_point,Slot.pairing_point,F.put_slice]
  refine hi (0,⟨1,one_pos⟩) _ _ (hO.join h.fit.one x) (hO.join h.fit.one ⟨_,hy⟩) ?_
  rw [show act (0,⟨1,one_pos⟩) = id from funext Gap.Fan.trivial_act,
    image_id,nodes_join,nodes_join]
  exact congrArg (nodes O ∪ ·) he

variable (hO : Symmetry.Cube.Cover F (r*(1/2+δ)) O)

include hO in
theorem outside : Symmetry.Cube.Cover F u (delayed F (l.index+1) O) := by
  let q : Sphere := (0,scale F (l.index+1))
  have he : (Mark.undo q).2.val = F.period^(-(-((F.long*(l.index+1):ℕ):ℤ))) := by
    rw [zpow_neg,← Slot.scale_lattice]
    rfl
  refine ⟨⟨Placement.legal_place _ _ hO.valid.1,Placement.tuned_place _ _ he hO.valid.2⟩,fun i => ?_⟩
  exact (hO.away i).move (q := q) (by
    change ‖(0:QFTInfra.Foundation.Point 2)‖ + (scale F (l.index+1)).val*u ≤ _
    rw [norm_zero,zero_add]
    exact l.down.inside)

include hO hi in
theorem delay :
    Gap.Fan.outer h o (l.index+1) O = probe h o (delayed F (l.index+1) O) := by
  have ht : Initial.Tested (probe h o (delayed F (l.index+1) O)) := ⟨_,fun _ => rfl⟩
  apply ContinuousLinearMap.ext
  refine congrFun ((Gap.Fan.outer_tested h o _ O).ext_point η ht fun w => ?_)
  rw [Gap.Fan.outer,ContinuousLinearMap.comp_apply,Initial.Window.shrink_point,probe,
    Slot.pairing_point,Slot.pairing_point,F.put_slice]
  have hd := outside l hO
  refine (hi (0,scale F (l.index+1)) _ _ (hd.join h.fit.one w)
    (hO.join h.fit.one (l.down.atom w)) ?_).symm
  have he : act (0,scale F (l.index+1)) = Item.scale (scale F (l.index+1)) := by
    funext x
    rw [act]
    cases x <;> simp [Placement.shift,Item.scale]
  rw [nodes_join,image_union,delayed,Initial.Place.restore,nodes_join,Zoom.atom,nodes_scale,he]
  rfl

include hO hi in
theorem restored (hv : r*(1/2+δ) ≤ u) (z : Site) (x : Mass F u) :
    view h o hv z O r (place r z (narrow l h x)) =
      probe h o (delayed F (l.index+1) O) x := by
  rw [view_place,shrink,← delay l h o hi hO]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Narrow
end
