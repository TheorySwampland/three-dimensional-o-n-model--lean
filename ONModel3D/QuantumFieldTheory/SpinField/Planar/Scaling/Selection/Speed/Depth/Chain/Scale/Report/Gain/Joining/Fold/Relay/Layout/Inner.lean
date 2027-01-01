module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.DistanceBound
import Mathlib.Tactic.Linarith

/-! Every inner leg, together with its original small wall, is strictly
inside the current integer wall. No independence from the central
insertion is needed for the inner template. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Layout.Zone

open Critical Reference
open Stress.Fixed.Construction.Mesh.Root
open Block (width width_pos center)
open QFTInfra.Foundation (Point radius)

variable {m N j L a w : ℕ} {p z : Site} {R ρ τ r : Spacing} {x : Point 2}
    (h : Zone m N j p R ρ τ r)

include h

theorem inside_wall (hx : Near L p ρ r x z) (he : radius x ≤ R.val/16)
    (hw : 3*(width L*height R r) ≤ 4*w) (ha : (a:ℝ) ≤ 2*ρ.val*r.val*width L) :
    dist z (center 0 L p)+(a:ℝ)+1 ≤ w := by
  have hp := Nat.one_le_cast (α := ℝ) |>.mpr (width_pos L)
  have hp₀ := zero_lt_one.trans_le hp
  have hw' : 3*((width L:ℝ)*height R r) ≤ 4*w := by exact_mod_cast hw
  have hu := mul_le_mul_of_nonneg_right ((Collision.norm_le_radius _).trans he)
    (mul_nonneg r.property.le hp₀.le)
  linarith only [ha,hw',hx.upper,hp,hu,mul_le_mul_of_nonneg_right h.ample hp₀.le,
    mul_le_mul_of_nonneg_right h.thick hp₀.le,mul_le_mul_of_nonneg_right (le_height R r).le hp₀.le]

theorem inner_box (hx : Near L p ρ r x z) (he : radius x ≤ R.val/16)
    (hw : 3*(width L*height R r) ≤ 4*w) (ha : (a:ℝ) ≤ 2*ρ.val*r.val*width L) :
    StatisticalMechanics.move (z-center 0 L p) (box a) ⊆ box (w-1) := by
  have hu := h.inside_wall hx he hw ha
  have hp : 1 ≤ w := Nat.one_le_cast (α := ℝ) |>.mp
    (by linarith only [hu,dist_nonneg (x := z) (y := center 0 L p),
      Nat.cast_nonneg (α := ℝ) a])
  intro y hy
  rw [mem_box_norm,Nat.cast_sub hp,Nat.cast_one]
  have hs := (Block.mem_move_box _ _ _).mp hy
  rw [dist_eq_norm] at hu
  linarith only [hu,hs,norm_le_norm_sub_add y (z-center 0 L p)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Layout.Zone
