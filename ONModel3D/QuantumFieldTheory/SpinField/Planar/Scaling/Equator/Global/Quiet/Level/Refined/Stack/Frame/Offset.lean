module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Frame.Curve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The displacement at the marker is of order δa², uniformly in the
radial Lipschitz norm. Dividing by the chord leaves an error of order δa. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack

namespace Portal

open Set Real Filter Biarc Metric
open Latitude (widths belt)
open Bow.Fan (Chart Wide Sweep radialSize Steady)
open scoped RealInnerProductSpace

variable {C D : ℝ}
namespace Input


theorem distance_bound : Bound (basis C D) distance :=
  (Bound.const 1).add ((zoom_bound.square.mul
    (center_bound.square.sub radial_bound.square)).over (by norm_num : (0:ℝ) < 4))

theorem drift_bound : Bound (basis C D) (fun i r => drift (i.zoom r) i.g r) :=
  (zoom_bound.square.mul (direction_bound.dot center_bound)).over (by norm_num : (0:ℝ) < 2)

theorem push_bound : VectorBound (basis C D) (fun i r => push (i.zoom r) i.g r) :=
  .make drift_bound.neg (zoom_bound.mul direction_bound.re) (zoom_bound.mul direction_bound.im)

theorem small_b : Close (basis C D) scale (fun i _ => i.b) (fun _ _ => 0) :=
  close fun i => i.low i.left

theorem small_c : Close (basis C D) scale (fun i _ => i.c) (fun _ _ => 0) :=
  close fun i => i.low i.right

theorem margin_close : Close (basis C D) scale margin distance := by
  refine ((Close.same scale distance_bound).add
    (small_c.mul (Close.same scale drift_bound))).congr ?_ ?_
  · filter_upwards with i r hr
    exact (level_eq (i.normal_one hr) _ _).symm
  filter_upwards with i r _
  rw [zero_mul,add_zero]

theorem scaled {x : Input C D → ℝ} (hx : ∀ i, |x i| * i.u ≤ i.δ*i.a^2) :
    Close (basis C D) scale (fun i _ => x i*i.u/i.a) (fun _ _ => 0) := by
  apply close
  intro i
  rw [abs_div,abs_mul,abs_of_pos i.range.1,abs_of_pos i.chord.1,div_le_iff₀ i.chord.1]
  exact (hx i).trans (le_of_eq (by unfold scale; ring))

theorem displacement :
    Close (basis C D) scale (fun i r => i.error r / i.a) (fun _ _ => 0) := by
  have h := (scaled (C := C) (D := D) (x := c) right).sub (scaled (x := b) left)
  have k := ((Bound.const 4).mul (zoom_bound (C := C) (D := D)).square).div
    denominator_bound denominator
  refine (((Close.same scale k).mul h).mul (Close.same scale normalized_height)).congr ?_ ?_
  · filter_upwards with i r _
    have hu := i.range.1
    simp only [error,deviation,div_eq_mul_inv]
    field_simp
  filter_upwards with i r _
  rw [sub_zero,mul_zero,zero_mul]

theorem error_close : Close (basis C D) scale error (fun _ _ => 0) := by
  refine (displacement.mul (Close.same scale base_bound)).congr ?_ ?_
  · exact Eventually.of_forall fun i _ _ => div_mul_cancel₀ _ i.chord.1.ne'
  exact Eventually.of_forall fun _ _ _ => zero_mul _

theorem shift_close : Close (basis C D) scale shift (fun _ _ => 0) := by
  refine (displacement.mul (Close.same scale (Bound.const (-1/2)))).congr ?_ ?_
  · exact Eventually.of_forall fun i r _ => by unfold shift; ring
  exact Eventually.of_forall fun _ _ _ => zero_mul _

theorem depth_close : Close (basis C D) scale depth foot := by
  have h := (margin_close (C := C) (D := D)).add (error_close.mul (Close.same scale (Bound.const (1/2))))
  refine (h.div (Close.same scale height_bound) height_pos height_pos).congr ?_ ?_
  · exact Eventually.of_forall fun i r _ => by unfold depth; ring
  exact Eventually.of_forall fun i r _ => by rw [zero_mul,add_zero]; rfl

end Input

end Portal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack
end
