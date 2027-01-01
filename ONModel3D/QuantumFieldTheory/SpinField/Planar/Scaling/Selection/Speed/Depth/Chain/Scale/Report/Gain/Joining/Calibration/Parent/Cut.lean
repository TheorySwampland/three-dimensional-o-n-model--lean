module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Port
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Part
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster.Match

/-! Every active and boundary digit admits the same compression
delay when the output is a singleton packet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent

open Network Network.Flow Acceleration Finset
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Packing (Grid)
open Slot (Mass Local Room point)
open Lag (Cut Collar)
open Initial (Tested)
open Initial.Place (Invariant)
open Symmetry.Cube (probe)
open Cluster (Scheme child child_output)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r H δ γ : ℝ} {m n : ℕ} {η : Wide}
    (g : Scheme F u r H δ m n) (h : Room F u η γ) (o : F.Tables)
    (c : Collar F u r (r*δ/10) n) (z : Site) (i : Grid m)
    {O : Family} (hO : Symmetry.Cube.Cover F u O)
    (hi : Invariant F (Flow.value F.cost F.period_pos o η.width))

include g h in
theorem open_cut : ‖(c.cut i).z‖ + (Slot.scale F n).val < u := by
  have hs : ‖(c.cut i).z‖ ≤ 1/6 := Shift.position_le c.shift i
  have ht := mul_le_mul_of_nonneg_right h.lower (Slot.scale F n).property.le
  have hr := mul_le_mul_of_nonneg_right (le_trans (le_abs_self _) c.shift) g.geometry.slack.le
  linarith only [ht,c.narrow,hs,h.lower,hr,g.geometry.thin]

theorem home_part (x : Bundle.Pair F u r) (q : ℝ) :
    Bundle.home z (Bundle.extend F r g.room {z} (part g η z i q x)) =
      c.move h i (x.2 (address z i)) := by
  have he := Cluster.term_child g η h c i q ((0:ℝ),x) (y := z) rfl (packet g z i).1
    (child_output z i)
  rw [part,Precision.Raise.extend_part]
  exact (congrArg (Bundle.home z) (Cluster.term_diag g η (packet g z i).1 x q
    (child_output z i) (card_singleton _))).symm.trans he

include hi hO in
theorem read_part (x : Bundle.Pair F u r) (q : ℝ) :
    view h o g.room z O r (part g η z i q x) =
      probe h o (port (c.cut i) O) (x.2 (address z i)) := by
  rw [view,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,home_part g h c]
  exact read_cut h o _ hO hi (open_cut g h c i) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent
end
