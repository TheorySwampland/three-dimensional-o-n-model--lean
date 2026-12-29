module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Probe.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Matched.Scale
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Matched.Scale
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Compare the aligned response at the origin with the magnetic leg
on a thermal row. Two nested radii may differ by a factor of three. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Pilot

open StatisticalMechanics PhaseDiagram
open Equator.Window.Ramp.Budget.Plan.Scale (leg)
open NonGaussian.Threshold (axial)
open Thermal.Dose (arm)

variable {b : Length.Band} {α C : ℝ} {r d : ℕ}

private theorem magnetic_le (h : Power.Row (XY.freeState b) α C d) (hr : 1 ≤ r)
    (hrd : r ≤ d) :
    Equator.Window.Prediction.magnetic (XY.freeState b) r ≤
      Real.sqrt C * leg (XY.freeState b) r := by
  have hC := zero_lt_one.trans_le h.constant
  have ha := Probe.leg_pos h.free r
  apply le_of_sq_le_sq _ (by positivity)
  rw [Matched.sq_magnetic (Length.in_band b.property), mul_pow, Real.sq_sqrt hC.le,
    Probe.leg_sq h.free]
  rw [div_le_iff₀ (by positivity)]
  refine (Probe.volume h hr hrd).2.trans ?_
  have hh : (r:ℝ)^3 ≤ ((r:ℝ)+1)^3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh
    (h.free.axial_nonneg _)) hC.le).trans_eq ?_
  ring

private theorem expand (h : Power.Row (XY.freeState b) α C d) (hr : 1 ≤ r)
    (hrd : r ≤ d) (hd : d ≤ 3*r) :
    leg (XY.freeState b) r ≤ 6 * C * leg (XY.freeState b) d := by
  have hc := zero_lt_one.trans_le h.constant
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have hv := (Probe.volume h hr hrd).1.trans (mul_le_mul_of_nonneg_left
    ((Length.mono (Length.in_band b.property) hrd).trans (Probe.volume h (hr.trans hrd) le_rfl).2) hc.le)
  have hp := Probe.leg_pos h.free d
  apply le_of_sq_le_sq _ (by positivity)
  rw [Probe.leg_sq h.free,mul_pow,Probe.leg_sq h.free]
  refine le_of_mul_le_mul_left (hv.trans ?_) (by positivity)
  have he : (d:ℝ)^3 ≤ (3*(r:ℝ))^3 := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hd) _
  have hh := h.free.axial_nonneg d
  nlinarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ C^2 * axial (XY.freeState b) d by positivity),
    show 0 ≤ C^2 * (r:ℝ)^3 * axial (XY.freeState b) d by positivity]

theorem arm_radius (ht : Current.BoundedTwist) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (b : Length.Band) (r d : ℕ), 1 ≤ r → r ≤ d → d ≤ 3*r →
      (d:ℝ) * m b ≤ 1 → arm b (box r) 0 ≤ D * leg (XY.freeState b) d := by
  obtain ⟨H,hH,harm⟩ := Endpoint.arm_level ht
  obtain ⟨α,C,_,_,hC,hrow⟩ := Power.rows_of_current ht
  have hc := zero_lt_one.trans_le hC
  have hh := zero_lt_one.trans_le hH
  let B := H * Real.sqrt (8 * Critical.slidingConstant) * Real.sqrt C * (6*C)
  refine ⟨max 1 B, le_max_left .., ?_⟩
  intro b r d hr hrd hd hm
  have hb := Length.in_band b.property
  have h := hrow b b.property d hm
  have ht' := harm b hb (r+1) (by omega)
  rw [Nat.add_sub_cancel] at ht'
  have hs := Matched.shifted hb hr
  have hy := (magnetic_le h hr hrd).trans (mul_le_mul_of_nonneg_left
    (expand h hr hrd hd) (Real.sqrt_nonneg _))
  refine ht'.trans ((mul_le_mul_of_nonneg_left
    (hs.trans (mul_le_mul_of_nonneg_left hy (Real.sqrt_nonneg _))) hh.le).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) (Probe.leg_pos h.free d).le)
  unfold B
  simp only [mul_assoc, le_refl]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Pilot
