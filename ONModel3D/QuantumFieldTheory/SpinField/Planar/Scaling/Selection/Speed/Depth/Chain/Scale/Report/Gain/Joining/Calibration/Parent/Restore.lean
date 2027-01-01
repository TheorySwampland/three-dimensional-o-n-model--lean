module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Outside
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Output

/-! Restoring the parent scale is exactly the controlled delay
in every allowed physical exterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent

open Network Network.Flow Acceleration
open Slot (Mass Local Room scale)
open Letter.Period.Magnetic
open Initial (Tested)
open Initial.Place (Invariant)
open Symmetry.Cube (delayed probe)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r δ γ : ℝ} {η : Wide}
    (l : Length F u r δ) (h : Room F u η γ) (o : F.Tables)
    (hv : r*(1/2+δ) ≤ u) (z : Site)
    {O : Family} (hO : Symmetry.Cube.Cover F u O)

theorem shrink (x : Mass F u) :
    widen hv (narrow l h x) = Initial.Window.shrink h (l.index+1) x := by
  apply N.ext
  intro t
  let f := (N.eval (Local F u)).flip t
  have hf : Tested f := ⟨t,fun _ => rfl⟩
  have ht : Tested (f.comp (widen hv)) := Turn.tested_reindex _ _ hf
  refine congrFun ((l.down.tested η h.fit.one h.upper ht).ext_point η
    (Initial.Window.shrink_tested h _ t) ?_) x
  intro w
  change f (widen hv (narrow l h (Slot.point η w))) =
    f (Initial.Window.shrink h (l.index+1) (Slot.point η w))
  rw [narrow,Zoom.move_point,widen_point,Initial.Window.shrink_point]
  rfl

include hO in
theorem restore (hi : Invariant F (Flow.value F.cost F.period_pos o η.width))
    (x : Mass F u) :
    view h o hv z O r (place r z (narrow l h x)) =
      probe h o (delayed F (l.index+1) O) x := by
  rw [view_place,shrink,← delay h o _ hO hi]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent
end
