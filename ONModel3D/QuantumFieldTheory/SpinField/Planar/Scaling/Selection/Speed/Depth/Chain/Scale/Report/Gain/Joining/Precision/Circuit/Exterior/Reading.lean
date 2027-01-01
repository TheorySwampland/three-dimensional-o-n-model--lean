module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Exterior.Separation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Product.Move

/-! Recover a singleton view in its local coordinates and remove arbitrary permutations of the input nodes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Exterior

open Network Network.Flow Finset Acceleration Calibration
open Slot (Room Mass scale)
open Letter.Period.Magnetic
open Initial.Place (Valid Invariant act)
open Initial (Tested)
open Placement (shift center_shift last_shift hole_shift)
open Mark.Tree (nodes mem_nodes nodes_join)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Support (Space Fiber Layout)
open Symmetry.Cube (Away Cover probe)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v r s γ : ℝ} {η : Wide} {o : F.Tables}
    {X Y : Finset Site} {O : Family}

variable {T : Space F v r X →L[ℝ] ℝ}
    (hA : 1 ≤ F.protect) (hi : Invariant F (Flow.value F.cost F.period_pos o η.width))

structure Reading (η : Wide) (o : F.Tables) (O : Family)
    (T : Space F v r X →L[ℝ] ℝ) : Prop where
  tested : Tested T
  point : ∀ w, T (Support.point η w) = Flow.value F.cost F.period_pos o η.width (Flow.join O w.val)

theorem act_one (z : QFTInfra.Foundation.Point 2) :
    act (z,⟨1,one_pos⟩) = Placement.shift z := by
  funext x
  simp only [act,Flow.scale_one]

theorem act_identity : act (0,⟨1,one_pos⟩) = id := by
  rw [act_one]
  funext x
  cases x <;> simp [Placement.shift]

include hA hi in
theorem Reading.permute (ht : Reading η o O T) (hO : Separation F v r X O)
    (w w' : Fiber F v r X) (hw : nodes w.val = nodes w'.val) :
    T (Support.point η w) = T (Support.point η w') := by
  rw [ht.point,ht.point]
  refine hi (0,⟨1,one_pos⟩) _ _ (hO.join hA w) (hO.join hA w') ?_
  rw [act_identity,image_id,nodes_join,nodes_join,hw]

include hi in
theorem Reading.at_parent {z : Site} {T : Space F v r {z} →L[ℝ] ℝ}
    (ht : Reading η o O T) (hO : Separation F v r {z} O) (h : Room F u η γ) (hv : v ≤ u) :
    T = Parent.view h o hv z (Placement.translate (-(r • embed z)) O) r := by
  apply ContinuousLinearMap.ext
  refine congrFun (Parent.on_points η ht.tested (Parent.view_tested h o hv z _) ?_)
  intro w
  rw [ht.point,Parent.view_point,probe,Slot.pairing_point,F.put_slice]
  refine hi (-(r • embed z),⟨1,one_pos⟩) _ _ (hO.join h.fit.one w)
    ((hO.recenter (mem_singleton_self _)).join h.fit.one (Bundle.recenter z w)) ?_
  rw [nodes_join,nodes_join,image_union,act_one]
  have he (x : Family) : nodes (Placement.translate (-(r • embed z)) x) =
      (nodes x).image (Placement.shift (-(r • embed z))) := by
    rw [← neg_smul,Turn.translated]
  exact congrArg₂ (· ∪ ·) (he O).symm (he w.val).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Exterior
end
