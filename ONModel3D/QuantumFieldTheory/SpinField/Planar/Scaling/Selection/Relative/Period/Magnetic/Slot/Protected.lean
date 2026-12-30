module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Slot.Place
import Mathlib.Tactic.Linarith

/-! Protected cubes give simultaneous legality after placement.
The Euclidean radii of individual items are controlled by their
clearances in the coordinate cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Placement

open MeasureTheory Network Network.Flow
open Network.Flow.Slot (price size shrinkBy ValidLocal Local)
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Volume (unitVolume unitVolume_pos)

variable {κ : Type} {F : Frame κ} {u v η : ℝ}
    {b c : Point 2} {a : Spacing} {w z : Family}

def Inside (F : Frame κ) (b : Point 2) (r : ℝ) (w : Family) : Prop :=
  ∀ i, ‖(w.2 i).center - b‖ + F.protect * (w.2 i).last F.ratio.val < r

theorem inside_place (hw : ValidLocal F u w) (b : Point 2) (a : Spacing) :
    Inside F b (a.val*u) (place b a w) := by
  intro i
  change ‖(shift b (Item.scale a (w.2 i))).center - b‖ +
    F.protect * (shift b (Item.scale a (w.2 i))).last F.ratio.val < _
  rw [center_shift,add_sub_cancel_right,last_shift,Item.center_scale,Item.last_scale,
    norm_smul,Real.norm_of_nonneg a.property.le,mul_left_comm F.protect,← mul_add]
  exact mul_lt_mul_of_pos_left (hw.2.2 i) a.property

theorem Inside.free (hw : Inside F b u w) (hz : Inside F c v z) (h : u+v ≤ ‖b-c‖) :
    FreePair F.protect F.ratio.val w z := by
  intro i j
  left
  let x := (w.2 i).center
  let y := (z.2 j).center
  have hl := (dist_triangle b x c).trans (add_le_add_right (dist_triangle x y c) _)
  rw [dist_comm b x,dist_eq_norm,dist_eq_norm,dist_eq_norm,dist_eq_norm] at hl
  apply lt_of_lt_of_le _ (Current.Multiple.norm_le_radius (x-y))
  dsimp only [x,y] at hl ⊢
  linarith only [hw i,hz j,h,hl]

theorem local_place (hw : ValidLocal F u w) {p : ℤ} (ha : a.val = F.period^p)
    (hb : ‖b‖ + a.val*u ≤ v) : ValidLocal F v (place b a w) := by
  refine ⟨legal_place b a hw.1,tuned_place b a ha hw.2.1,fun i => ?_⟩
  have hs := inside_place hw b a i
  let x := ((place b a w).2 i).center
  have h := norm_sub_le (x-b) (-b)
  rw [sub_neg_eq_add,sub_add_cancel,norm_neg] at h
  dsimp only [x] at h
  linarith only [h,hs,hb]

theorem local_join (hw : ValidLocal F u w) (hz : ValidLocal F u z)
    (h : FreePair F.protect F.ratio.val w z) : ValidLocal F u (join w z) := by
  refine ⟨Legal.join hw.1 hz.1 h,Flow.Slot.tuned_join F hw.2.1 hz.2.1,fun i => ?_⟩
  cases i using Fin.addCases with
  | left i => simpa only [join,Fin.append_left] using hw.2.2 i
  | right i => simpa only [join,Fin.append_right] using hz.2.2 i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Placement
end
