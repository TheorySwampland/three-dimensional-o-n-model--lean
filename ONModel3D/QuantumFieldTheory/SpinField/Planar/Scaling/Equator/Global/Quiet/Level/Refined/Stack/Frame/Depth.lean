module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Frame.Offset
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Frame.Reference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Positivity of the two square roots used in the rotation and control
of the coordinates of the transported pole. -/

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


theorem spindle_bound : VectorBound (basis C D) spindle := by
  have k : VectorBound (basis C D) (fun i r => pole (i.zoom r) (i.g.center r) (i.g.radius r)) :=
    .make ((Bound.const 2).sub distance_bound) (zoom_bound.mul center_bound.re)
      (zoom_bound.mul center_bound.im)
  apply (k.add (push_bound.scale small_c.left)).congr
  filter_upwards with i r hr
  exact (hub_eq (i.normal_one hr) _ _).symm

theorem radius_bound : Bound (basis C D) radius := zoom_bound.mul radial_bound

theorem length_close :
    Close (basis C D) scale lengthSq (fun i r => (i.distance r)^2+(i.radius r)^2) := by
  have h := (Close.same scale (radius_bound (C := C) (D := D))).square
  have k := ((small_c (C := C) (D := D)).mul (Close.same scale zoom_bound)).square
  refine ((margin_close.square.add h).add k).congr ?_ ?_
  · filter_upwards with i r _
    rw [lengthSq,spindle,hub,pole_length,margin,level,radius,mul_pow (i.zoom r) (size _ _ _),size,
      Real.sq_sqrt (by positivity)]
    ring
  filter_upwards with i r _
  ring

theorem normal_close :
    Close (basis C D) scale normalSq (fun i r => (i.radius r)^2) := by
  refine (length_close.sub (margin_close.add error_close).square).congr ?_ ?_
  · exact Eventually.of_forall fun _ _ _ => rfl
  exact Eventually.of_forall fun _ _ _ => by ring

theorem normal_pos : Positive (basis C D) normalSq := by
  apply normal_close.positive _ decays (Eventually.of_forall pos)
  exact ⟨(2/25)^2,by norm_num,Eventually.of_forall fun i _ hr =>
    pow_le_pow_left₀ (by norm_num) (i.radius_lb hr) 2⟩

theorem norm_bound : Bound (basis C D) (fun i r => √(i.normalSq r)) :=
  normal_close.left.sqrt normal_pos

theorem rise_estimate : Close (basis C D) scale riseSq refSq := by
  refine ((length_close.sub depth_close.square).sub shift_close.square).congr ?_ ?_
  · exact Eventually.of_forall fun _ _ _ => rfl
  exact Eventually.of_forall fun _ _ _ => by rw [zero_pow (by decide : 2 ≠ 0),sub_zero]; rfl

theorem rise_pos : Positive (basis C D) riseSq :=
  rise_estimate.positive ref_pos decays (Eventually.of_forall pos)

theorem rise_close : Close (basis C D) scale rise (fun i r => √(i.refSq r)) :=
  rise_estimate.sqrt rise_pos ref_pos

theorem target_bound : VectorBound (basis C D) target :=
  .make depth_close.left shift_close.left rise_close.left

theorem place_bound : VectorBound (basis C D) (fun i _ => place i.a) :=
  .make height_bound base_bound.neg (Bound.const 0)

end Input

end Portal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack
end
