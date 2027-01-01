module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Ring.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Mixed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The residual physical unit powers are paid from a tenth of a
power in the source scale and a twentieth in the annular radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Radial

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point)
open Source.Motion
open Source.Gate (width width_pos)
open scoped Topology

variable {t s u h R q a b r L : ℝ} {x : Point 2}

def reserve (r : ℝ) := (1+r)^(1/20:ℝ)

theorem reserve_one (hr : 0 ≤ r) : 1 ≤ reserve r :=
  one_le_rpow (le_add_of_nonneg_right hr) (by norm_num)

theorem reserve_small (hr : 0 ≤ r) (hh : r ≤ 1) : reserve r ≤ 2 := by
  refine (rpow_le_self_of_one_le (le_add_of_nonneg_right hr)
    (by norm_num : (1:ℝ)/20 ≤ 1)).trans ?_
  linarith only [hh]

theorem reserve_large (hr : 1 ≤ r) : reserve r ≤ 2*r^(1/20:ℝ) := by
  have hp := zero_lt_one.trans_le hr
  refine (rpow_le_rpow (show 0 ≤ 1+r by positivity)
    (show 1+r ≤ 2*r by linarith only [hr]) (by norm_num : (0:ℝ) ≤ 1/20)).trans ?_
  rw [Real.mul_rpow zero_le_two hp.le]
  exact mul_le_mul_of_nonneg_right (rpow_le_self_of_one_le one_le_two (by norm_num)) (by positivity)

theorem powers {ρ B : ℝ} (hr : 0 ≤ r) (hp : 0 < ρ) (hq : ρ ≤ 1) (hl : ρ ≤ B)
    (hu : B ≤ exp 1 * (1+r)^2) :
    ρ^(21/10:ℝ)*(B^(1/40:ℝ)+B^(-(1/40:ℝ))) ≤ ρ^2 * ((exp 1+1)*reserve r) := by
  have hb := hp.trans_le hl
  have ha : 0 < 1+r := by positivity
  have hh : ρ^4 ≤ ρ := by
    rw [show (4:ℕ)=3+1 by decide,pow_succ]
    exact mul_le_of_le_one_left hp.le (pow_le_one₀ hp.le hq)
  have h₁ : (ρ^4*B)^(1/40:ℝ) ≤ exp 1*reserve r := by
    have he := (mul_le_of_le_one_left hb.le (hh.trans hq)).trans hu
    refine (rpow_le_rpow (by positivity) he (by norm_num : (0:ℝ) ≤ 1/40)).trans ?_
    rw [Real.mul_rpow (exp_pos _).le (sq_nonneg _),← Real.rpow_natCast_mul ha.le]
    rw [Nat.cast_ofNat]
    have hd : (2:ℝ)*(1/40) = 1/20 := by norm_num
    rw [hd]
    exact mul_le_mul_of_nonneg_right
      (rpow_le_self_of_one_le (one_le_exp zero_le_one) (by norm_num)) (by positivity)
  have h₂ : (ρ^4*B⁻¹)^(1/40:ℝ) ≤ reserve r :=
    (Real.rpow_le_one (by positivity)
      (by rw [← div_eq_mul_inv,div_le_one hb]; exact hh.trans hl) (by norm_num)).trans (reserve_one hr)
  rw [Real.mul_rpow (by positivity) hb.le,← Real.rpow_natCast_mul hp.le] at h₁
  rw [Real.mul_rpow (by positivity) (inv_pos.mpr hb).le,← Real.rpow_natCast_mul hp.le,
    Real.inv_rpow hb.le,← Real.rpow_neg hb.le] at h₂
  have he : ρ^(21/10:ℝ) = ρ^2*ρ^((4:ℕ)*(1/40:ℝ)) := by
    rw [← Real.rpow_natCast,← Real.rpow_add hp]
    norm_num
  rw [he,mul_assoc,add_mul,one_mul,mul_add]
  exact mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (sq_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Radial
end
