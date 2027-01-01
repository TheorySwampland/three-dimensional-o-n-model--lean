module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Ring.Variables
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! In the inner annuli, the Hölder loss is only an eighth
of the available power of radius. -/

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

theorem positive_amount : 0 < amount r u q := by
  have ht := h.fast
  have hr := h.positive
  have he := h.nonneg
  unfold amount reserve thin
  positivity

theorem early (hr : r ≤ 1) : thin (r*speed u q) ≤ 3*r^(-(1/8:ℝ)) := by
  have hp := h.positive
  have ht := h.moving
  have he : 1+(r*speed u q)⁻¹ ≤ 3*r⁻¹ := by
    rw [mul_inv]
    have hh : (speed u q)⁻¹ ≤ 2 := by
      rw [← one_div,div_le_iff₀ h.fast]
      linarith only [h.low hr]
    have hi := (one_le_inv₀ hp).mpr hr
    linarith only [hi,mul_le_mul_of_nonneg_left hh (inv_pos.mpr hp).le]
  rw [thin,Real.rpow_neg hp.le]
  refine (rpow_le_rpow (by positivity) he (by norm_num : (0:ℝ) ≤ 1/8)).trans ?_
  rw [Real.mul_rpow (by norm_num) (by positivity),Real.inv_rpow hp.le]
  exact mul_le_mul_of_nonneg_right (rpow_le_self_of_one_le (by norm_num) (by norm_num))
    (by positivity)

theorem near (hr : r ≤ 1) : amount r u q ≤ 48*r^(7/8:ℝ) := by
  have h₀ := h.positive
  have hp := h.fast
  have ht : 1+r*speed u q ≤ 2 := by
    linarith only [mul_le_of_le_one_right h₀.le h.slow,hr]
  have hs := (reserve_one h₀.le)
  have hf : 0 ≤ thin (r*speed u q) := by unfold thin; positivity
  have hh : (1+r*speed u q)^3*speed u q^3*r/(1+u^2*q) ≤ 2^3*1*r := by
    refine (div_le_self (by positivity) h.numerator).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ (by positivity) ht _)
      (pow_le_one₀ hp.le h.slow) (by positivity) (by positivity)) h₀.le
  refine (mul_le_mul (mul_le_mul hh (reserve_small h₀.le hr) (zero_le_one.trans hs)
    (by positivity)) (h.early hr) hf (by positivity)).trans_eq ?_
  rw [show (7/8:ℝ) = 1 + -(1/8:ℝ) by norm_num,Real.rpow_add h₀,Real.rpow_one]
  ring

theorem slow_window (hu : r*u ≤ 1) :
    speed u q ≤ 8*L^2/(1+u*r^2) := by
  have hp := h.time.1
  have hr := h.positive
  have hq := h.nonneg
  have hl := one_le_pow₀ h.span (n := 2)
  have hh : 1+u^2*q ≤ 2 := by
    have he := pow_le_one₀ (mul_nonneg hr.le hp) hu (n := 2)
    linarith only [he,mul_le_mul_of_nonneg_left h.square (sq_nonneg u)]
  rw [speed,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hh
    (show 0 ≤ 1+u*r^2 by positivity),mul_le_mul_of_nonneg_left h.lower hp,hl]

theorem fast_window (hu : 1 ≤ r*u) : speed u q ≤ 5*L^2*u := by
  have hp := h.time.1
  have hr := h.positive
  have hq := h.nonneg
  have hl := one_le_pow₀ h.span (n := 2)
  have hh : 1 ≤ (r*u)^2 := one_le_pow₀ hu
  rw [speed,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h.lower (sq_nonneg u),hh,
    le_mul_of_one_le_left (mul_nonneg (sq_nonneg u) hq) hl,mul_nonneg (sq_nonneg L) hp]

end Variables
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Radial
end
