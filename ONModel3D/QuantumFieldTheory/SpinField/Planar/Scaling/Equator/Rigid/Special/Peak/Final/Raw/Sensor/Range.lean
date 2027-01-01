module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Model
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Sensor.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Bounds for the chart under a small change of curvature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point)
open Source.Motion

namespace Raw.Tile

variable {P T : Tile} {B L R a C D₀ H : ℝ} {q z p x : Point 2}

structure Shallow (P : Tile) (B a R : ℝ) : Prop extends Patch P B where
  level : a/2 ≤ P.s
  upper : P.s ≤ a
  large : 1 ≤ R
  thin : a*R^4 ≤ 1/10000
  depth : P.h ≤ a^4
  horizon : P.t ∈ Icc (0:ℝ) 1
  room : a ≤ P.side
  center : ‖P.center‖ ≤ R
  extent : ‖P.center‖ ≤ R*P.side

namespace Shallow

variable (h : Shallow P B a R)
include h

theorem pos : 0 < a := h.curve.trans_le h.upper

theorem radius : 0 < R := one_pos.trans_le h.large

theorem small_level : a ≤ 1 := by
  have hh := le_mul_of_one_le_right h.pos.le (one_le_pow₀ h.large (n := 4))
  exact (hh.trans h.thin).trans (by norm_num)

theorem base : a*R^2 ≤ 1/10000 :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.large (by decide : 2 ≤ 4)) h.pos.le).trans h.thin

theorem radial (hy : ‖x‖ ≤ 2*R) : Q P.s x ≤ 4*(a*R^2) := by
  refine (mul_le_mul h.upper ((quadratic_norm x).trans
    (pow_le_pow_left₀ (norm_nonneg _) hy 2)) (Source.quadratic_nonneg _) h.pos.le).trans_eq ?_
  ring

theorem small_J (hy : ‖x‖ ≤ 2*R) : J P.s x P.u ∈ Icc (1:ℝ) (1+4*(a*R^2)) := by
  have hn := Q_nonneg h.curve.le x
  have ht := h.toPatch.slot_positive x
  constructor
  · exact (one_le_div ht).mpr (add_le_add le_rfl (mul_le_of_le_one_left hn h.time.2))
  exact (div_le_self (D_pos h.curve.le x).le (h.toPatch.slot_le x)).trans
    (add_le_add le_rfl (h.radial hy))

theorem center_bound : ‖P.center‖ ≤ 2*R := by linarith only [h.center,h.large]

theorem speed_bounds :
    1 ≤ P.speed ∧ P.speed ≤ 4 ∧ |P.speed-exp P.t| ≤ 12*(a*R^2) := by
  have he := (exp_le_exp.mpr h.horizon.2).trans exp_one_lt_three.le
  have hf := one_le_exp_iff.mpr h.horizon.1
  obtain ⟨h₁,h₂⟩ := h.small_J h.center_bound
  rw [h.rate]
  have hu := mul_le_mul he h₂ (one_pos.trans_le h₁).le (by norm_num)
  refine ⟨one_le_mul_of_one_le_of_one_le hf h₁,by linarith only [hu,h.base],?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr (le_mul_of_one_le_right (exp_pos _).le h₁)),
    ← mul_sub_one]
  exact (mul_le_mul he (show J P.s P.center P.u - 1 ≤ 4*(a*R^2) by linarith only [h₂])
    (sub_nonneg.mpr h₁) (by norm_num)).trans_eq (by ring)

theorem narrow_bound : P.width ≤ 12*a*P.side := by
  have hu := h.pos
  have ht := h.curve
  have hh := h.sensor.1
  have he := (exp_le_exp.mpr h.horizon.2).trans exp_one_lt_three.le
  have hd : D P.s P.center ≤ 2 := by
    unfold D
    linarith only [h.radial h.center_bound,h.base]
  have hs : a/2 ≤ √P.s := h.level.trans (le_sqrt_of_sq_le (by rw [sq]; exact mul_le_of_le_one_right ht.le (h.upper.trans h.small_level)))
  have hc : a^4 ≤ a^3 := pow_le_pow_of_le_one hu.le h.small_level (by decide)
  rw [h.scale,breadth,chartScale,exp_shiftTime P.t ht.le,slot,quadratic_atPoint ht.le]
  refine (mul_le_mul_of_nonneg_left (div_le_self (show 0 ≤ exp P.t * D P.s P.center / √P.s from div_nonneg (mul_pos (exp_pos _) (D_pos ht.le P.center)).le (sqrt_nonneg _))
    (one_le_pow₀ (h.toPatch.slot_le P.center) (n := 2))) hh.le).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ (sqrt_pos.mpr ht)]
  refine (mul_le_mul (h.depth.trans hc) (mul_le_mul he hd (D_pos ht.le _).le
    (by norm_num)) (mul_pos (exp_pos _) (D_pos ht.le _)).le (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul (mul_le_mul_of_nonneg_left h.room
    (by positivity : 0 ≤ 12*a)) hs (by positivity) (by have := h.positive; positivity))
  exact le_of_eq (by ring)

end Shallow

end Raw.Tile

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
