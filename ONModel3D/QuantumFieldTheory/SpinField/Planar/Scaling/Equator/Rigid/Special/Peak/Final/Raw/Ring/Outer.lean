module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Ring.Small
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Away from the central angular strip use the radial decay at
the source center. The two distances are now comparable up to a
fixed power of the profile length. -/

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

theorem outer_power (hu : 1 ≤ r*u) :
    (1+r*speed u q)^3 * (1+r*u)^(-(3:ℝ)) ≤ (5*L^2)^3 := by
  have hl := one_le_pow₀ h.span (n := 2)
  have hp := h.positive
  have hv := h.fast
  have hh : 1+r*speed u q ≤ 5*L^2*(1+r*u) := by
    linarith only [mul_le_mul_of_nonneg_left (h.fast_window hu) hp.le,hl]
  have hu' : 0 < 1+r*u := by linarith only [hu]
  rw [rpow_neg hu'.le,rpow_ofNat,mul_inv_le_iff₀ (pow_pos hu' _),← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hh _

theorem outer_speed (hu : 1 ≤ r*u) :
    speed u q^3*r/(1+u^2*q) ≤ (5*L^2)^3*(4*L^2)/r := by
  have hp := h.positive
  have hv := h.fast
  have ht := h.time.1
  have hq := h.nonneg
  rw [div_le_div_iff₀ (by positivity) hp]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hv.le (h.fast_window hu) 3) hp.le) hp.le).trans ?_
  rw [mul_pow, mul_assoc ((5*L^2)^3),mul_assoc ((5*L^2)^3),mul_assoc ((5*L^2)^3)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he := mul_le_of_le_one_right (sq_nonneg u) h.time.2
  linarith only [mul_le_mul_of_nonneg_left h.lower (sq_nonneg u),
    mul_le_mul_of_nonneg_right he (sq_nonneg r),sq_nonneg L]

theorem outer (hr : 1 ≤ r) (hu : 1 ≤ r*u) :
    amount r u q*(1+r*u)^(-(3:ℝ)) ≤
      6*(5*L^2)^6 * (4*L^2) * r^(-(19/20:ℝ)) := by
  have hp := h.positive
  have he := h.fast
  have hi := h.time.1
  have hq := h.nonneg
  have hf : 0 ≤ thin (r*speed u q) := by unfold thin; positivity
  have ha : 0 < reserve r := one_pos.trans_le (reserve_one hp.le)
  calc
    _ = (1+r*speed u q)^3 * (1+r*u)^(-(3:ℝ)) *
        (speed u q^3*r/(1+u^2*q)) * reserve r * thin (r*speed u q) := by
      unfold amount
      ring
    _ ≤ (5*L^2)^3 * ((5*L^2)^3*(4*L^2)/r) * (2*r^(1/20:ℝ)) * 3 := by
      exact mul_le_mul (mul_le_mul
        (mul_le_mul (h.outer_power hu) (h.outer_speed hu) (by positivity) (by positivity))
        (reserve_large hr) ha.le (by positivity)) (h.peripheral hr) hf (by positivity)
    _ = _ := by
      rw [show -(19/20:ℝ) = 1/20-1 by norm_num,rpow_sub hp,rpow_one]
      ring

end Variables
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Radial
end
