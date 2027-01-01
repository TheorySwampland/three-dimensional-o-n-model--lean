module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Place.Align
import Mathlib.Tactic.Linarith

/-! The exterior of a local cube admits both separated items and
old marks enclosing the cube. This exterior is stable under moving
to a child frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery

open Network Network.Flow
open Initial.Place (act center last Valid Clear)
open QFTInfra.Foundation (radius Point)
open Critical (Spacing)
open Mark (undo)

variable {κ : Type} {F : Frame κ} {u v : ℝ} {O : Family} {x : Item} {q : Sphere}

def Outside (F : Frame κ) (u : ℝ) (x : Item) : Prop :=
  u + F.protect * x.last F.ratio.val ≤ ‖x.center‖ ∨
    radius x.center + 2*u ≤ x.hole F.protect

structure Exterior (F : Frame κ) (u : ℝ) (O : Family) : Prop where
  valid : Valid F O
  outside : ∀ i, Outside F u (O.2 i)

theorem Outside.free (h : Outside F u x) (hA : 1 ≤ F.protect) {y : Item}
    (hy : ‖y.center‖ + F.protect * y.last F.ratio.val < u) :
    Free F.protect F.ratio.val x y := by
  rcases h with h|h
  · left
    refine lt_of_lt_of_le ?_ (Current.Multiple.norm_le_radius _)
    linarith only [hy,h,norm_sub_norm_le x.center y.center]
  right; right
  rw [Within,radius_flip]
  have ht := Current.Multiple.radius_triangle x.center (-y.center)
  have hn : radius (-y.center) = radius y.center := by simpa using radius_flip 0 y.center
  rw [hn,← sub_eq_add_neg] at ht
  have hp := mul_pos (zero_lt_one.trans_le hA) (Item.last_pos F.ratio_ge y)
  linarith only [hy,h,ht,hp,Current.Multiple.radius_le_norm y.center]

theorem Exterior.join (h : Exterior F u O) (hA : 1 ≤ F.protect) (w : Slot.Local F u) :
    Valid F (Flow.join O w.val) :=
  ⟨Legal.join h.valid.1 w.property.1 fun i j => (h.outside i).free hA (w.property.2.2 j),
    Slot.tuned_join F h.valid.2 w.property.2.1⟩

theorem moved_center (q : Sphere) (x : Item) :
    (act (undo q) x).center = q.2.val⁻¹ • (x.center - q.1) := by
  rw [center]
  change q.2.val⁻¹ • x.center + -(q.2.val⁻¹ • q.1) = _
  rw [smul_sub,sub_eq_add_neg]

theorem apart_move (h : q.2.val*u + F.protect * x.last F.ratio.val ≤ ‖x.center-q.1‖) :
    Outside F u (act (undo q) x) := by
  left
  rw [moved_center,norm_smul_of_nonneg (inv_pos.mpr q.2.property).le,last]
  change u + F.protect * (q.2.val⁻¹ * x.last _) ≤ _
  rw [mul_left_comm F.protect,le_inv_mul_iff₀ q.2.property,mul_add,mul_inv_cancel_left₀ q.2.property.ne']
  exact h

theorem Outside.move (h : Outside F v x) (hs : ‖q.1‖ + q.2.val*u ≤ v) :
    Outside F u (act (undo q) x) := by
  rcases h with h|h
  · apply apart_move
    linarith only [h,hs,norm_sub_norm_le x.center q.1]
  right
  rw [moved_center,Stress.Geometry.radius_smul (inv_pos.mpr q.2.property).le,
    act,Placement.hole_shift,Item.hole_scale]
  change q.2.val⁻¹ * radius _ + 2*u ≤ q.2.val⁻¹ * x.hole F.protect
  rw [le_inv_mul_iff₀ q.2.property,mul_add,mul_inv_cancel_left₀ q.2.property.ne']
  have ht := Current.Multiple.radius_triangle x.center (-q.1)
  have hn : radius (-q.1) = radius q.1 := by simpa using radius_flip 0 q.1
  rw [hn,← sub_eq_add_neg] at ht
  linarith only [h,hs,ht,Current.Multiple.radius_le_norm q.1]

theorem Outside.clear (h : Outside F v x) (hs : ‖q.1‖ + q.2.val < v) : Clear F q x := by
  rcases h with h | h
  · left
    refine lt_of_lt_of_le ?_ (Current.Multiple.norm_le_radius _)
    linarith only [h,hs,norm_sub_norm_le x.center q.1]
  right
  have ht := Current.Multiple.radius_triangle x.center (-q.1)
  have hn : radius (-q.1) = radius q.1 := by simpa using radius_flip 0 q.1
  rw [hn,← sub_eq_add_neg] at ht
  have hp : 0 < q.2.val := q.2.property
  linarith only [h,hs,hp,ht,Current.Multiple.radius_le_norm q.1]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery
end
