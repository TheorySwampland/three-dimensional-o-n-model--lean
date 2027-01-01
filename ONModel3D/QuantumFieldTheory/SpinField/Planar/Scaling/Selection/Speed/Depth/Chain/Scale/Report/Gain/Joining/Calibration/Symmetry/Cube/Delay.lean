module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Push
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Column.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Trace.Remote

/-! A delayed exterior reading can be put back on the original
child scale by enlarging the exterior alone. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube

open Network Network.Flow Finset
open Slot (Local Mass Room point scale)
open Mark.Tree (nodes_join nodes_scale)
open Letter.Period.Magnetic
open Initial.Place (act Invariant restore clear_inside)
open Gap.Fan (outer outer_tested)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u γ : ℝ} {η : Wide}
    (h : Room F u η γ) (o : F.Tables) (d : ℕ) (O : Family)

def delayed (F : Frame κ) (d : ℕ) (O : Family) :=
  let q := Mark.undo (0,scale F d)
  Placement.place q.1 q.2 O

theorem far {O : Family} (ho : Mark.Book.Remote F O) :
    Mark.Book.Remote F (delayed F d O) := by
  apply Initial.Place.remote (q := (0,scale F d)) ⟨ho.legal,ho.tuned⟩ (Slot.scale_lattice F d)
  intro i
  refine clear_inside ?_ (ho.clear i)
  change QFTInfra.Foundation.radius (0 : QFTInfra.Foundation.Point 2) + (scale F d).val ≤ 1
  have hz : QFTInfra.Foundation.radius (0 : QFTInfra.Foundation.Point 2) = 0 := by
    simpa using (Network.Volume.dist_center 0 0).symm
  rw [hz,zero_add]
  exact Slot.scale_le_one _ _

theorem delay {O : Family} (ho : Mark.Book.Remote F O)
    (hi : Invariant F (Flow.value F.cost F.period_pos o η.width)) :
    outer h o d O = probe h o (delayed F d O) := by
  have ht : Initial.Tested (probe h o (delayed F d O)) := ⟨_,fun _ => rfl⟩
  apply ContinuousLinearMap.ext
  exact congrFun ((outer_tested h o d O).ext_point η ht (fun w => by
    rw [outer,ContinuousLinearMap.comp_apply,Initial.Window.shrink_point,probe,
      Slot.pairing_point,Slot.pairing_point,F.put_slice]
    have hd := Cover.of_remote (far d ho) h.upper
    refine (hi (0,scale F d) _ _ (hd.join h.fit.one w) (Initial.Place.global_valid h ho d w) ?_).symm
    have he : act (0,scale F d) = Item.scale (scale F d) := by
      funext x
      rw [act]
      cases x <;> simp [Placement.shift,Item.scale]
    rw [nodes_join,image_union,delayed,restore,nodes_join,nodes_scale,he]))

theorem at_zero : outer h o 0 O = probe h o O := by
  ext x
  rw [outer,ContinuousLinearMap.comp_apply,Gap.Column.shrink_zero]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube
end
