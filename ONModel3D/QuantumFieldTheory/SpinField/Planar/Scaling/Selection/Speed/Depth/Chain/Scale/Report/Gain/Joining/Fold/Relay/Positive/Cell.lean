module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Restore.Terminal.Parent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Undo the common child displacement before finding the parent.
Half-open cells determine a unique parent even when a coordinate
is negative or lies exactly on the boundary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive

open Critical Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open QFTInfra.Foundation (Point)
open Layout (point mesh)
open Restore.Terminal (parent mesh_parent)
open scoped Classical

variable {m : ℕ} {p : Site}

def coarse (m : ℕ) (p z : Site) : Site :=
  fun i => ⌊((z i - p i : ℤ):ℝ) / width m⌋

theorem divide (m : ℕ) (x : ℝ) :
    ⌊(⌊x⌋:ℝ) / width m⌋ = ⌊x / width m⌋ := by
  have hw : (0:ℝ) < width m := Nat.cast_pos.mpr (width_pos m)
  refine Int.floor_eq_iff.mpr ⟨?_,?_⟩
  · rw [le_div_iff₀ hw]
    have he := (le_div_iff₀ hw).mp (Int.floor_le (x/(width m:ℝ)))
    have h : ⌊x/(width m:ℝ)⌋ * (width m:ℤ) ≤ ⌊x⌋ := Int.le_floor.mpr (by exact_mod_cast he)
    exact_mod_cast h
  exact (div_le_div_of_nonneg_right (Int.floor_le _) hw.le).trans_lt (Int.lt_floor_add_one _)

theorem coarse_point (m : ℕ) (p : Site) (r : Spacing) (x : Point 2) :
    coarse m p (point p r x) = point 0 (parent m r) x := by
  funext i
  simp only [coarse,point,Pi.add_apply,Pi.zero_apply,zero_add,add_sub_cancel_left,
    Collision.cell,mesh_parent,mul_comm (width m:ℝ),← div_div]
  exact divide m _

theorem block_error (m : ℕ) (p z : Site) :
    ‖z-p-width m • coarse m p z‖ ≤ (width m:ℝ) := by
  have hw : (0:ℝ) < width m := Nat.cast_pos.mpr (width_pos m)
  refine (pi_norm_le_iff_of_nonneg hw.le).mpr fun i => ?_
  let y := ((z i-p i:ℤ):ℝ)
  have he := (le_div_iff₀ hw).mp (Int.floor_le (y/(width m:ℝ)))
  have hi := (div_lt_iff₀ hw).mp (Int.lt_floor_add_one (y/(width m:ℝ)))
  simp only [Pi.sub_apply,nsmul_eq_mul,Pi.mul_apply,Pi.natCast_apply,coarse,Int.norm_eq_abs,
    Int.cast_sub,Int.cast_mul,Int.cast_natCast]
  dsimp only [y] at he hi
  rw [Int.cast_sub] at he hi
  exact abs_le.mpr ⟨by linarith only [he,hw],by linarith only [hi]⟩

theorem displacement (hp : ‖p‖ ≤ (width m:ℝ)) (r : Spacing) (x : Point 2) :
    ‖point p r x - width m • point 0 (parent m r) x‖ ≤ 2*(width m:ℝ) := by
  rw [← coarse_point m p r x]
  have hh := norm_add_le p (point p r x-p-width m • coarse m p (point p r x))
  rw [← add_sub_assoc,← add_sub_assoc,add_sub_cancel_left] at hh
  exact hh.trans ((add_le_add hp (block_error m _ _)).trans_eq (two_mul _).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive
end
