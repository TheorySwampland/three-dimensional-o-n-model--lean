module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Ring.Small
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A small source-center displacement permits a price that decays
in the position of the moving probe. Integrating the angular
denominator then gains two powers of radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Radial

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point)
open Source.Motion
open Source.Gate (width width_pos)
open scoped Topology

variable {t s u R q a r L : ℝ} {x : Point 2}

namespace Variables

variable (h : Variables L u q r)
include h

theorem moving_power (hr : 1 ≤ r) :
    (1+r*speed u q)^3*(1+r*speed u q)^(-(12/5:ℝ)) ≤ 2*r^(3/5:ℝ) := by
  have hp := h.positive
  have he := h.moving
  have hh : 1+r*speed u q ≤ 2*r := by
    linarith only [hr,mul_le_of_le_one_right hp.le h.slow]
  have ht : 0 < 1+r*speed u q := by positivity
  rw [← Real.rpow_natCast,← Real.rpow_add ht,
    show ((3:ℕ):ℝ)+ -(12/5:ℝ) = 3/5 by norm_num]
  refine (rpow_le_rpow ht.le hh (by norm_num : (0:ℝ) ≤ 3/5)).trans ?_
  rw [Real.mul_rpow zero_le_two hp.le]
  exact mul_le_mul_of_nonneg_right (rpow_le_self_of_one_le one_le_two (by norm_num))
    (by positivity)

theorem central_power (hu : r*u ≤ 1) :
    speed u q^3 ≤ (8*L^2)^3/(1+u*r^2)^2 := by
  have hp := h.time.1
  have hh : 1 ≤ 1+u*r^2 := le_add_of_nonneg_right (by positivity)
  refine (pow_le_pow_left₀ h.fast.le (h.slow_window hu) 3).trans ?_
  rw [div_pow]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ hh (by decide))

theorem central (hr : 1 ≤ r) (hu : r*u ≤ 1) :
    amount r u q*(1+r*speed u q)^(-(12/5:ℝ)) ≤
    12*(8*L^2)^3 * (r^(33/20:ℝ)/(1+u*r^2)^2) := by
  have hp := h.positive
  have he := h.fast
  have hi := h.time.1
  have hf : 0 ≤ thin (r*speed u q) := by unfold thin; positivity
  have hm := h.moving_power hr
  have hd := h.central_power hu
  have hv := reserve_large hr
  have hw := h.peripheral hr
  have ha : 0 < reserve r := one_pos.trans_le (reserve_one hp.le)
  let y := 1+r*speed u q
  have hy : 0 < y := by unfold y; positivity
  calc
    _ = y^3 * y^(-(12/5:ℝ)) * speed u q^3 * r * reserve r * thin (r*speed u q) /
        (1+u^2*q) := by unfold amount y; ring
    _ ≤ 2*r^(3/5:ℝ) * ((8*L^2)^3/(1+u*r^2)^2) * r *
        (2*r^(1/20:ℝ)) * 3 := by
      refine (div_le_self (by positivity) h.numerator).trans ?_
      exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul hm hd (by positivity) (by positivity)) hp.le) hv ha.le
          (by positivity)) hw hf (by positivity)
    _ = _ := by
      rw [show (33/20:ℝ) = 3/5+1+1/20 by norm_num,rpow_add hp,rpow_add hp,rpow_one]
      ring

end Variables

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Radial
end
