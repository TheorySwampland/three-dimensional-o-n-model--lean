module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Sensor.Shape
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The displacement between two inverse charts is estimated in tile units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point)
open Source.Motion

namespace Raw.Tile

variable {P T : Tile} {B L R a C D₀ H : ℝ} {q z p x : Point 2}

structure Paired (P T : Tile) (B a R : ℝ) : Prop where
  left : Shallow P B a R
  right : Shallow T B a R
  time : P.t = T.t
  side : P.side = T.side
  center : P.center = T.center

namespace Paired

variable (e : Paired P T B a R)
include e

theorem reverse : Paired T P B a R :=
  ⟨e.right,e.left,e.time.symm,e.side.symm,e.center.symm⟩

theorem shifted (w : Point 2) (hp : ‖p‖ ≤ 768)
    (hx : ‖P.index (w-P.width • p)‖ ≤ 1) :
    ‖T.sample (P.index (w-P.width • p))-(w-T.width • p)‖ ≤
      20000*(a*R^3)*(T.side*T.speed) := by
  let y := P.index (w-P.width • p)
  have hy : ‖y‖ ≤ 1 := hx
  have hs := e.left.sample_bound hy
  rw [e.time,e.side,show P.source y = T.source y by rw [source,source,e.side,e.center]] at hs
  have hk : ‖T.sample y - P.sample y‖ ≤ 48*(a*R^3)*T.side := by
    rw [← dist_eq_norm]
    have hi := dist_triangle_right (T.sample y) (P.sample y) ((-exp T.t) • T.source y)
    rw [dist_eq_norm (T.sample y) ((-exp T.t) • T.source y),
      dist_eq_norm (P.sample y) ((-exp T.t) • T.source y)] at hi
    linarith only [hi,e.right.sample_bound hy,hs]
  have ht := e.left.narrow_bound
  rw [e.side] at ht
  have hd : ‖(w-P.width • p)-(w-T.width • p)‖ ≤ 24*a*T.side*768 := by
    rw [sub_sub_sub_cancel_left,← sub_smul,norm_smul,Real.norm_eq_abs]
    have hh : |T.width-P.width| ≤ 24*a*T.side := abs_le.mpr
      ⟨by linarith only [ht,e.right.toPatch.width,e.left.toPatch.width],
        by linarith only [e.right.narrow_bound,e.left.toPatch.width,e.right.toPatch.width]⟩
    exact mul_le_mul hh hp (norm_nonneg _) ((abs_nonneg _).trans hh)
  have hh := e.left.pos
  have hr := e.left.radius
  have hp' := e.right.positive
  have hb := mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right hh.le (one_le_pow₀ e.left.large (n := 3))) hp'.le
  refine (norm_sub_le_norm_sub_add_norm_sub _ (P.sample y) _).trans ?_
  have hv : P.sample y = w-P.width • p := by
    unfold y sample source index
    rw [smul_inv_smul₀ e.left.positive.ne',add_comm P.center,sub_add_cancel,
      moving_original _ e.left.curve.le e.left.time]
  rw [hv] at hk ⊢
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_right hp'.le e.right.speed_bounds.1) (by positivity : 0 ≤ 20000*(a*R^3)))
  linarith only [hk,hd,hb,mul_pos hh hp']

theorem nearby (hc : 0 ≤ C) (hd : 0 ≤ D₀)
    (hf : UniformForm C) (hw : UniformWeight D₀) (hz : ‖z‖ ≤ 1)
    (w : Point 2) (hp : ‖p‖ ≤ 768) (hx : ‖P.index (w-P.width • p)‖ ≤ 1)
    (f : T.Regular B L q) :
    |T.transverse z (T.sample (P.index (w-P.width • p))) p-T.body z w p| ≤
      cost C D₀ L * (20000*(a*R^3)) := by
  have hl := zero_le_one.trans f.cost
  have ht := mul_pos f.positive f.fast
  have hk : 0 ≤ cost C D₀ L := by unfold cost; positivity
  refine (f.transverse_diff hc hd hf hw hz (T.sample (P.index (w-P.width • p)))
    (w-T.width • p) p).trans ((mul_le_mul_of_nonneg_left (e.shifted w hp hx)
      (div_nonneg hk ht.le)).trans_eq ?_)
  rw [← mul_assoc,mul_right_comm,div_mul_cancel₀ _ ht.ne']

end Paired

end Raw.Tile

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
