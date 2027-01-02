module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Extend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Retained

/-! Read a subdomain in its original units and original frame. The product is taken on the subdomain itself. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Mask

open Finset Network Network.Flow Acceleration
open Scaling.Selection.Letter.Period.Magnetic
open Support (Space Fiber)
open Precision.Circuit
open Mark.Tree (nodes nodes_join)
open Scaling.Selection.Letter.Period.Magnetic.Recovery.Full (empty_join)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {θ : Wide} {o : F.Tables}
    {r u v : ℝ} {X V : Finset Site}
    {T : Table.Map (Fiber F u r X)} {Z : Table.Map (Fiber F v r V)}

def sectionMap (hr : 0 < r) (hu : r/2 ≤ u) (hA : 1 ≤ F.protect)
    (hs : r/2 < 1/2) (θ : Wide) (T : Table.Map (Fiber F u r X)) :
    ContinuousMultilinearMap ℝ (fun _ : ↥X => Space F (r/2) r {0}) ℝ :=
  ((N.eval _).flip T).compContinuousMultilinearMap
    (ContinuousMultilinearMap.domDomCongr X.equivFin.symm
      ((Start.layout F hr hu X.equivFin.symm).product θ hA hs))

theorem agree (hi : Initial.Place.Invariant F (Flow.value F.cost F.period_pos o θ.width))
    (ht : Exterior.Reading θ o Placement.empty ((N.eval _).flip T))
    (hz : Exterior.Reading θ o Placement.empty ((N.eval _).flip Z))
    (x : Fiber F u r X) (z : Fiber F v r V) (he : nodes x.val = nodes z.val) :
    ((N.eval _).flip T) (Support.point θ x) =
      ((N.eval _).flip Z) (Support.point θ z) := by
  rw [ht.point,hz.point,empty_join,empty_join]
  refine hi (0,⟨1,one_pos⟩) _ _ ⟨x.property.1,x.property.2.1⟩
    ⟨z.property.1,z.property.2.1⟩ ?_
  rw [Exterior.act_identity,image_id,he]

set_option maxHeartbeats 1000000 in
theorem section_displays (hr : 0 < r) (hu : r/2 ≤ u) (hA : 1 ≤ F.protect)
    (hs : r/2 < 1/2) (hi : Initial.Place.Invariant F (Flow.value F.cost F.period_pos o θ.width))
    (ht : Exterior.Reading θ o Placement.empty ((N.eval _).flip T)) :
    Displays θ T (sectionMap hr hu hA hs θ T) := by
  intro p a ha
  have hn := Arranged.layout θ p X.equivFin.symm hr hu hA hs
  exact test (ha.same hn) ht.tested (agree hi ht ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Mask
end
