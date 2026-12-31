module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Forest.Outside
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support.Carrier
import Mathlib.Tactic.Linarith

/-! Register the actual physical radii of the supported families.
The upper cutoff is dilated with the graph, so its weight agrees
exactly with the one used for the input measure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Forest

open MeasureTheory Set

open Network Network.Flow Network.Diagram
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open Letter.Period.Magnetic.Placement (place
  center_shift marks_shift first_shift last_shift)
open Acceleration.Support (Carrier)

variable {κ : Type} {F : Frame κ} {u r L : ℝ} {X : Finset Site} {w : Flow.Family}

theorem registered_place (hw : Carrier F u r X w) (hA : 0 ≤ F.protect)
    (hL : L ≤ F.protect) (hu : u ≤ 2) (b : Point 2) (a : Spacing) :
    Registered F.protect F.ratio.val L (a.val*2) (place b a w) := by
  refine registered hA F.ratio_ge hL fun i => ?_
  obtain ⟨x,_,hx⟩ := hw.2.2 i
  change F.protect * (Letter.Period.Magnetic.Placement.shift b ((w.2 i).scale a)).last F.ratio.val ≤ _
  rw [last_shift,Item.last_scale,mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_left (norm_nonneg _)).trans (hx.le.trans hu)) a.property.le

private theorem gaps_place (b : Point 2) (a : Spacing) (w : Flow.Family) :
    gaps (place b a w).2 (a.val*2) = gaps w.2 2 := by
  simp only [place,Letter.Period.Magnetic.Placement.translate,Slot.shrinkBy,gaps,Function.comp_apply,
    first_shift,center_shift,Volume.omega_translate,Item.center_scale,Item.first_scale]
  exact Volume.omega_scale (fun i => (w.2 i).center) (fun i => (w.2 i).first)
    a.property zero_le_two

theorem price_place (F : Frame κ) (η : ℝ) (b : Point 2) (a : Spacing) (w : Flow.Family) :
    scaleWeight F.cost (markPrice F.ratio.val) η (η*gapRate F.ratio.val) (a.val*2) (place b a w)
      = Slot.price F η w := by
  have he : count (place b a w).2 = count w.2 := by
    simp only [count,place,Letter.Period.Magnetic.Placement.translate,Slot.shrinkBy,Function.comp_apply,marks_shift,Item.marks_scale]
    rfl
  rw [scaleWeight,he,gaps_place,Slot.price,Slot.size,mul_assoc η (gapRate F.ratio.val),← mul_add]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Forest
end
