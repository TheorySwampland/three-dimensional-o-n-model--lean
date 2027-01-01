module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Exterior.Space

/-! After moving to a single child the full exterior becomes remote already
at the smaller parent radius. Only the contained cut enters the ambient probe. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Narrow

open Finset Network Network.Flow Acceleration
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Packing (Grid)
open Slot (Mass Room)
open Initial (Tested)
open Initial.Place (Invariant)
open Symmetry.Cube (probe)
open Cluster (Scheme)
open Stress.Fixed.Construction.Mesh.Root
open Lag (Cut Collar)

variable {κ : Type} {F : Frame κ} {u v r H δ γ : ℝ} {m n : ℕ} {η : Wide}
    (g : Scheme F u r H δ m n) (h : Room F u η γ) (o : F.Tables)
    (c : Cut F u n) {O : Family} (hO : Symmetry.Cube.Cover F v O)
    (hi : Invariant F (Flow.value F.cost F.period_pos o η.width))

include hO in
theorem remote (hc : ‖c.z‖ + (Slot.scale F n).val < v) :
    Mark.Book.Remote F (port c O) :=
  Initial.Place.remote (q := (c.z,Slot.scale F n)) hO.valid (Slot.scale_lattice _ _)
    (fun i => (hO.away i).clear hc)

include hO hi in
theorem read_cut (hc : ‖c.z‖ + (Slot.scale F n).val < v) (x : Mass F u) :
    probe h o O (c.push h x) = probe h o (port c O) x := by
  have ht : Tested (probe h o O) := ⟨_,fun _ => rfl⟩
  have hx : Tested (probe h o (port c O)) := ⟨_,fun _ => rfl⟩
  refine congrFun ((tested_cut h c ht).ext_point η hx ?_) x
  intro w
  rw [ContinuousLinearMap.comp_apply,c.point,probe,probe,Slot.pairing_point,Slot.pairing_point,
    F.put_slice]
  have hr := Symmetry.Cube.Cover.of_remote (remote c hO hc) h.upper
  have hw : Slot.ValidLocal F v (c.label w).val :=
    Placement.local_place w.property (Slot.scale_lattice F n)
      ((add_le_add_right (mul_le_of_le_one_right (Slot.scale F n).property.le
        (h.upper.le.trans (by norm_num))) _).trans hc.le)
  refine (hi (c.z,Slot.scale F n) _ _ (hr.join h.fit.one w)
    (hO.join h.fit.one ⟨_,hw⟩) ?_).symm
  rw [Mark.Tree.nodes_join,image_union,port,Initial.Place.restore,Mark.Tree.nodes_join]
  exact congrArg (Mark.Tree.nodes O ∪ ·) (Initial.Place.nodes (c.z,Slot.scale F n) w.val).symm

variable (p : Collar F u r (r*δ/10) n) (i : Grid m)

include g h in
theorem open_cut : ‖(p.cut i).z‖ + (Slot.scale F n).val < r*(1/2+δ) := by
  have ht := Precision.Circuit.Exterior.center_inside g h (address 0 i)
  have hz : Block.index 0 m (address 0 i) = 0 := (Bundle.lattice m).same i 0
  rw [hz,address,Cluster.fine_child] at ht
  exact ht

include hi in
theorem read_part (z : Site) (hO : Symmetry.Cube.Cover F (r*(1/2+δ)) O)
    (x : Bundle.Pair F u r) (q : ℝ) :
    view h o g.room z O r (part g η z i q x) =
      probe h o (port (p.cut i) O) (x.2 (address z i)) := by
  rw [view,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,home_part g h p]
  exact read_cut h o _ hO hi (open_cut g h p i) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Narrow
end
