module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Frame.Complex
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Sample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Uniform bounds for the planar chart, the marker and its transverse
height normalized by the distance to the nearest meeting point. -/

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


theorem center_bound : PlaneBound (basis C D) (fun i => i.g.center) :=
  .of_steady (fun i => i.sweep.center) (fun i => i.wide.small)

theorem direction_bound : PlaneBound (basis C D) (fun i => normal i.g) :=
  .of_steady (fun i => normal_steady i.sweep i.wide)
    (d := 1) (fun i _ h => (i.normal_one h).le)

theorem radial_bound : Bound (basis C D) (fun i => i.g.radius) := by
  refine ⟨max 1 C,le_max_left ..,Eventually.of_forall fun i => ⟨?_,?_⟩⟩
  · intro r hr
    rw [abs_of_pos (lt_of_lt_of_le (by norm_num) (i.wide.size r hr).1)]
    exact (i.wide.size r hr).2.trans ((by norm_num : (1:ℝ)/2 ≤ 1).trans (le_max_left ..))
  intro r hr t ht
  exact (i.sweep.radius r hr t ht).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (abs_nonneg _))

theorem location_bound : PlaneBound (basis C D) F := by
  apply PlaneBound.of_steady (d := 4) (fun i => i.marker.motion)
  intro i r hr
  have he : dist (i.F r) (axis i.g r i.b) = size i.g r i.b := i.marker.edge r hr
  have hb := (i.low i.left).trans i.unit
  have hρ := i.wide.size r hr
  have hs : size i.g r i.b ≤ 2 := by
    rw [size,Real.sqrt_le_iff]
    have hh := pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [sq_abs] at hh
    exact ⟨by norm_num,by linarith only [hh,pow_le_pow_left₀ (by linarith only [hρ.1]) hρ.2 2]⟩
  have ha : ‖axis i.g r i.b‖ ≤ 2 := by
    refine (norm_add_le ..).trans ?_
    rw [norm_smul,Real.norm_eq_abs,i.normal_one hr,mul_one]
    linarith only [i.wide.small r hr,hb]
  rw [← dist_zero_right]
  refine (dist_triangle _ (axis i.g r i.b) _).trans ?_
  rw [dist_zero_right,he]
  linarith only [ha,hs]

theorem normalized_height :
    Bound (basis C D) (fun i r => ⟪normal i.g r,i.F r-i.g.center r⟫/i.u) := by
  refine ⟨max 1 D,le_max_left ..,Eventually.of_forall fun i => ⟨?_,?_⟩⟩
  · intro r hr
    rw [abs_div,abs_of_pos i.range.1,div_le_iff₀ i.range.1]
    exact (i.marker.height r hr).trans (mul_le_mul_of_nonneg_right (le_max_right ..) i.range.1.le)
  intro r hr t ht
  have hh := i.marker.drift r hr t ht
  rw [Real.dist_eq] at hh
  rw [Real.dist_eq,← sub_div,abs_div,abs_of_pos i.range.1,div_le_iff₀ i.range.1,
    mul_right_comm]
  exact hh.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right ..) i.range.1.le) (abs_nonneg _))

theorem denominator :
    Positive (basis C D) (fun i r => 4+‖i.zoom r • i.F r‖^2) :=
  ⟨4,by norm_num,Eventually.of_forall fun _ _ _ => le_add_of_nonneg_right (sq_nonneg _)⟩

theorem denominator_bound :
    Bound (basis C D) (fun i r => 4+‖i.zoom r • i.F r‖^2) :=
  (Bound.const 4).add (location_bound.scale zoom_bound).square

theorem mark_bound : VectorBound (basis C D) mark := by
  have h := location_bound.scale (zoom_bound (C := C) (D := D))
  exact .make (((Bound.const 4).sub h.square).div denominator_bound denominator)
    (((Bound.const 4).mul h.re).div denominator_bound denominator)
    (((Bound.const 4).mul h.im).div denominator_bound denominator)

end Input

end Portal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack
end
