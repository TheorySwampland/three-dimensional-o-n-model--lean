module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.View
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Lag.Grid

/-! The isolated output is read in the unique frame of its
single child. The exterior of this frame is remote. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent

open Network Network.Flow Acceleration Finset
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Packing (Grid)
open Slot (Mass Local Room point)
open Lag (Cut Collar)
open Initial (Tested)
open Initial.Place (Invariant act restore)
open Mark.Tree (nodes_join)
open Symmetry.Cube (probe)

variable {κ : Type} {F : Frame κ} {u r H δ γ : ℝ} {m n : ℕ} {η : Wide}
    (h : Room F u η γ) (o : F.Tables) (c : Cut F u n)
    {O : Family} (hO : Symmetry.Cube.Cover F u O)
    (hi : Invariant F (Flow.value F.cost F.period_pos o η.width))

def port (c : Cut F u n) (O : Family) :=
  let q := Mark.undo (c.z,Slot.scale F n)
  Placement.place q.1 q.2 O

include hO in
theorem port_remote (hc : ‖c.z‖ + (Slot.scale F n).val < u) :
    Mark.Book.Remote F (port c O) :=
  Initial.Place.remote (q := (c.z,Slot.scale F n)) hO.valid (Slot.scale_lattice _ _)
    (fun i => (hO.away i).clear hc)

theorem tested_cut {L : Mass F u →L[ℝ] ℝ} (ht : Tested L) :
    Tested (L.comp (c.push h)) := by
  obtain ⟨t,ht⟩ := ht
  exact ⟨N.pull c.label (c.ratio η) c.measurable (c.measurable_ratio η)
    (Lag.priceFactor_pos F η n).le (c.ratio_bound h) t,fun _ => ht _⟩

include hi hO in
theorem read_cut (hc : ‖c.z‖ + (Slot.scale F n).val < u) (x : Mass F u) :
    probe h o O (c.push h x) = probe h o (port c O) x := by
  have ht : Tested (probe h o O) := ⟨_,fun _ => rfl⟩
  have hx : Tested (probe h o (port c O)) := ⟨_,fun _ => rfl⟩
  refine congrFun ((tested_cut h c ht).ext_point η hx ?_) x
  intro w
  rw [ContinuousLinearMap.comp_apply,c.point,probe,probe,Slot.pairing_point,Slot.pairing_point,
    F.put_slice]
  have hr := Symmetry.Cube.Cover.of_remote (port_remote c hO hc) h.upper
  refine (hi (c.z,Slot.scale F n) _ _ (hr.join h.fit.one w)
    (hO.join h.fit.one (c.label w)) ?_).symm
  rw [nodes_join,image_union,port,Initial.Place.restore,nodes_join]
  exact congrArg (Mark.Tree.nodes O ∪ ·) (Initial.Place.nodes (c.z,Slot.scale F n) w.val).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent
end
