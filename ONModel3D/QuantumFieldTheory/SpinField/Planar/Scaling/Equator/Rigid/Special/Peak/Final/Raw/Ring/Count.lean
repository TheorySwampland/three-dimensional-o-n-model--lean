module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Ring.Ratio
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The common angular side fits every sensor center in the annulus.
Its reciprocal is controlled by the normalized displacement of the
moving point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Radial

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point)
open Source.Motion
open Source.Gate (width width_pos)
open scoped Topology

variable {t s u h R q a b r L : ℝ} {x : Point 2}

namespace Region

variable (e : Region s u R x)
include e

theorem positive_speed : 0 < speed u (Q s x) := speed_pos e.time.1 (Q_nonneg e.curve.le _)

theorem positive_extent : 0 < extent s u R := extent_pos e.curve e.time.1 e.positive

theorem active : 0 < length s ‖x‖ := div_pos e.center (width_pos e.curve)

theorem speed_upper :
    speed u (Q s x) ≤ 1600^2 * speed u (s*R^2) :=
  speed_comparison e.time.1 (Q_nonneg e.curve.le _) (mul_nonneg e.curve.le (sq_nonneg R))
    e.coordinate.1 e.coordinate.2

theorem speed_lower :
    speed u (s*R^2) ≤ 1600^2 * speed u (Q s x) :=
  speed_comparison e.time.1 (mul_nonneg e.curve.le (sq_nonneg R)) (Q_nonneg e.curve.le _)
    e.coordinate.2 e.coordinate.1

theorem fits : 2000*extent s u R*speed u (Q s x) ≤ width s := by
  have hp := count_pos e.curve e.time.1 e.positive
  have hw := width_pos e.curve
  have hc : R*speed u (s*R^2) ≤ width s*count s u R := by
    rw [count,length,mul_add,← mul_assoc,mul_div_cancel₀ _ hw.ne']
    exact le_add_of_nonneg_left (mul_nonneg hw.le zero_le_one)
  rw [extent,← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [hc,mul_le_mul_of_nonneg_left e.speed_upper e.positive.le,
    mul_pos hw hp]

theorem count_le : count s u R ≤ 10^8*(1+length s ‖x‖*speed u (Q s x)) := by
  have hw := width_pos e.curve
  have hl : length s R ≤ 20 * length s ‖x‖ := by
    rw [length,length,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [e.radial.1]) hw.le
  have hr := e.active
  have hh := mul_le_mul hl e.speed_lower
    (speed_pos e.time.1 (mul_nonneg e.curve.le (sq_nonneg R))).le (by positivity)
  unfold count
  linarith only [hh,mul_pos hr e.positive_speed]

theorem count_lower : 1+length s ‖x‖*speed u (Q s x) ≤ 10^8*count s u R := by
  have hw := width_pos e.curve
  have hl : length s ‖x‖ ≤ 20 * length s R := by
    rw [length,length,← mul_div_assoc]
    exact div_le_div_of_nonneg_right e.radial.2 hw.le
  have hr : 0 < length s R := div_pos e.positive hw
  have hh := mul_le_mul hl e.speed_upper e.positive_speed.le (by positivity)
  unfold count
  linarith only [hh,mul_pos hr (speed_pos e.time.1 (mul_nonneg e.curve.le (sq_nonneg R)))]

theorem price :
    1 + width s/(extent s u R*speed u (Q s x)) ≤
      10^22*(1+(length s ‖x‖*speed u (Q s x))⁻¹) := by
  have hv := e.positive_speed
  have hw := width_pos e.curve
  have hc := count_pos e.curve e.time.1 e.positive
  have hr := e.positive
  have hx := e.center
  have he : width s/(extent s u R*speed u (Q s x)) =
      (‖x‖/R) * 10^12 * count s u R / (length s ‖x‖*speed u (Q s x)) := by
    unfold extent length
    field_simp
  rw [he,← one_div]
  have hq := mul_pos e.active hv
  have hk : ‖x‖/R ≤ 20 := (div_le_iff₀ hr).mpr e.radial.2
  have hh := mul_le_mul (mul_le_mul_of_nonneg_right hk (by norm_num : (0:ℝ) ≤ 10^12))
    e.count_le hc.le (by norm_num)
  apply le_of_mul_le_mul_right _ hq
  rw [add_mul,div_mul_cancel₀ _ hq.ne',mul_assoc (10^22:ℝ),add_mul,div_mul_cancel₀ _ hq.ne']
  linarith only [hh,hq]

end Region
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Radial
end
