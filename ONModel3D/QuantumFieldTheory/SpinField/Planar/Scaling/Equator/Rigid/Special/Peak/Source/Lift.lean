module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Budget
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Block.Positive

/-! A convergent scalar times a difference of two strongly
represented planes can be tested against any fixed lifted vector. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source

open Filter
open Selection.Threshold (Fiber)
open Thermal.Exclusion.Detection.Positive.Cross (Space Frame)
open Thermal.Exclusion.Detection.Positive.Cross.Block (sub_near norm_limit)
open scoped Topology

variable {ι : Type*} {u : Filter ι} {P : Fiber} {C : Frame P u}
    {V W : ι → Space} {x y : P.E} {a : ι → ℝ} {b : ℝ}

theorem lift_scale (hv : Tendsto (fun i => dist (V i) (C.lift i x)) u (𝓝 0))
    (ha : Tendsto a u (𝓝 b)) :
    Tendsto (fun i => dist (a i • V i) (C.lift i (b • x))) u (𝓝 0) := by
  have ht := (ha.norm.mul hv).add ((ha.sub_const b).norm.mul (C.norm x))
  rw [mul_zero, sub_self, norm_zero, zero_mul, add_zero] at ht
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) ht
  refine (dist_triangle _ (a i • C.lift i x) _).trans_eq ?_
  rw [dist_smul₀, map_smul, dist_eq_norm (a i • C.lift i x), ← sub_smul, norm_smul]

theorem secant_distance (hv : Tendsto (fun i => dist (V i) (C.lift i x)) u (𝓝 0))
    (hw : Tendsto (fun i => dist (W i) (C.lift i y)) u (𝓝 0))
    (ha : Tendsto a u (𝓝 b)) (z : P.E) :
    Tendsto (fun i => dist (a i • (V i - W i)) (C.lift i z)) u
      (𝓝 (dist (b • (x - y)) z)) := by
  have hz : Tendsto (fun i => dist (C.lift i z) (C.lift i z)) u (𝓝 0) := by
    simp only [dist_self, tendsto_const_nhds]
  simpa only [dist_eq_norm] using norm_limit (sub_near (lift_scale (sub_near hv hw) ha) hz)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source
