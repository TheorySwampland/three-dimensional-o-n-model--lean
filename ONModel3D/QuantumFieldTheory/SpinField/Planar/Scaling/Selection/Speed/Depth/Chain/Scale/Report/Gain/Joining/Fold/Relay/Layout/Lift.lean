module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.DistanceBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The fine template, its translate and the unshifted parent rounding
all fall within the same allowance. The parent is lifted through one
actual block center before it is placed on the original lattice. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Layout

open Critical Reference
open Stress.Fixed.Construction.Mesh.Root
open Block (width width_pos center)
open Stress (position)
open QFTInfra.Foundation (Point radius)

variable {m N j L : ℕ} {p : Site} {R ρ τ r a : Spacing}

theorem parent_error (ha : (mesh r).val * width m = a.val) (x : Point 2) :
    dist (center 0 m (Collision.cell a x)) (Collision.cell (mesh r) x) ≤ (width m:ℝ)+1 := by
  have he (u : Site) : position (mesh r) (center 0 m u) = position a u := by
    funext i
    simp only [position,center,zero_add,nsmul_eq_mul,Pi.mul_apply,Pi.natCast_apply,
      Int.cast_mul,Int.cast_natCast,← mul_assoc,ha]
  apply le_of_mul_le_mul_left _ (mesh r).property
  rw [dist_eq_norm,← TreeJet.Layout.position_dist,he,mul_add,ha,mul_one]
  exact (dist_triangle _ x _).trans
    (add_le_add (Collision.rounded_dist ..) ((dist_comm ..).trans_le (Collision.rounded_dist ..)))

namespace Zone

variable (h : Zone m N j p R ρ τ r)

include h

theorem nominal {u : Site} (hu : ‖u-p‖ ≤ (width m:ℝ)) (L : ℕ) (x : Point 2) :
    Near L p ρ r x (center 0 L (point u r x)) := by
  rw [Near,Block.center_dist,point,point,add_sub_add_right_eq_sub,mul_comm]
  have he := h.margin.trans h.thin
  exact mul_le_mul_of_nonneg_right (hu.trans (by linarith only [he,h.ample]))
    (Nat.cast_nonneg _)

theorem coarse (ha : (mesh r).val * width m = a.val) (hp : ‖p‖ ≤ (width m:ℝ))
    (L : ℕ) (x : Point 2) :
    Near L p ρ r x (center 0 L (center 0 m (Collision.cell a x))) := by
  have h₀ : dist (Collision.cell (mesh r) x) (point p r x) ≤ (width m:ℝ) := by
    rw [dist_comm,point,dist_eq_norm,add_sub_cancel_right]
    exact hp
  have he := (dist_triangle _ (Collision.cell (mesh r) x) _).trans (add_le_add (parent_error ha x) h₀)
  rw [Near,Block.center_dist,← dist_eq_norm,mul_comm]
  exact mul_le_mul_of_nonneg_right (he.trans (by
    linarith only [h.margin.trans h.thin,Nat.one_le_cast (α := ℝ) |>.mpr (width_pos m)]))
    (Nat.cast_nonneg _)

end Zone

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Layout
