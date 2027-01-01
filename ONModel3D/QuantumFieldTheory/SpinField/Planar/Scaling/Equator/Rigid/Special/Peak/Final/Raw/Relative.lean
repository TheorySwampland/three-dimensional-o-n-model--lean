module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Patch
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The quadratic coordinate only changes by the ratio of the side
length to the initial radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame cut)
open Source.Motion
open scoped Topology

variable {t s u h B C A : ℝ} {x y z p : Point 2}

open Equator.Quiet.Sphere

namespace Patch

variable {P : Tile} (e : Patch P B)
include e

omit e in
theorem lower : ‖P.center‖^2 ≤ 4*Source.quadratic P.center := by
  unfold Source.quadratic
  exact (pow_le_pow_left₀ (norm_nonneg P.center) (show ‖P.center‖ ≤ radius P.center from Collision.norm_le_radius _) 2).trans_eq (by ring)

theorem quadratic_pos : 0 < Source.quadratic P.center := by
  linarith only [(lower (P := P)),sq_pos_of_pos e.centre]

theorem radial_pos : 0 < Q P.s P.center := mul_pos e.curve e.quadratic_pos

theorem relative (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    |Q P.s (P.source x)-Q P.s (P.source y)| *‖P.center‖ ≤
      Q P.s P.center * (16*P.side*‖x-y‖) := by
  rw [Q,Q,Q,← mul_sub,abs_mul,abs_of_pos e.curve,mul_assoc,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ e.curve.le
  have he := quadratic_delta (P.source x) (P.source y)
  rw [e.shift] at he
  refine (mul_le_mul_of_nonneg_right
    (he.trans (mul_le_mul_of_nonneg_right (add_le_add (e.near hx) (e.near hy))
      (mul_nonneg e.positive.le (norm_nonneg _)))) e.centre.le).trans ?_
  linarith only [mul_le_mul_of_nonneg_right (lower (P := P)) (mul_nonneg e.positive.le (norm_nonneg (x-y)))]

theorem relative_le (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    |Q P.s (P.source x)-Q P.s (P.source y)| ≤ Q P.s P.center * (‖x-y‖/100) * 2 := by
  refine le_of_mul_le_mul_right ((e.relative hx hy).trans ?_) e.centre
  linarith only [mul_le_mul_of_nonneg_left e.small
      (mul_nonneg e.radial_pos.le (norm_nonneg (x-y))),
    mul_nonneg (mul_nonneg e.radial_pos.le e.positive.le) (norm_nonneg (x-y))]

theorem close (hx : ‖x‖ ≤ 1) :
    |Q P.s (P.source x)-Q P.s P.center| ≤ Q P.s P.center / 4 := by
  have he := e.relative_le hx (show ‖(0:Point 2)‖ ≤ 1 by norm_num)
  rw [show P.source 0 = P.center by simp [Tile.source],sub_zero] at he
  linarith only [he,e.radial_pos,mul_le_of_le_one_right e.radial_pos.le hx]

end Patch

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw
end
