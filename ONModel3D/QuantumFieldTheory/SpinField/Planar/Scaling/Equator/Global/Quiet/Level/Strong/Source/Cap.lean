module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Source.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Source.Trim
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Preserve the source on a neighborhood of a small disk. On
dilating this disk to radius one the new upper bound depends only
on the local strength. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong

open Critical Filter MeasureTheory Real Set
open Critical.Interaction (radius)
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (future space)
open NonGaussian (betaChi)
open scoped Topology ContDiff

variable {Q : FieldLaw 2} {Δ c A : ℝ} {F : Point 2 → ℝ}
    {hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ}
    {X : Lp ℝ 2 Q.toMeasure}

open Inversion (denominator denominator_pos)

variable {r T : ℝ} {x : Point 2}

def capField (Δ T r : ℝ) (x : Point 2) : ℝ :=
  T * Sphere.weight (3-Δ) x * trim 63 (r⁻¹ • x)

theorem capField_upper (hT : 0 ≤ T) (Δ r : ℝ) :
    Upper (3-Δ) T (capField Δ T r) :=
  (Upper.spherical (3-Δ) hT).mul
    ((trim_smooth 63).comp (show ContDiff ℝ ∞ (fun x : Point 2 => r⁻¹ • x)
      by fun_prop)).contDiffOn (fun x => trim_nonneg 63 _) (fun x => trim_le 63 _)

theorem capField_near (hr : 0 < r) (hx : ‖x‖ ≤ 3*r) (Δ T : ℝ) :
    capField Δ T r x = T * Sphere.weight (3-Δ) x := by
  have ht : ‖r⁻¹ • x‖ ≤ 3 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hr).le,inv_mul_le_iff₀ hr,mul_comm]
    exact hx
  have hs : radius (r⁻¹ • x)^2 ≤ 36 :=
    calc
      _ ≤ (2*‖r⁻¹ • x‖)^2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) (Collision.Ring.radius_le_two_norm _) 2
      _ ≤ (2*3:ℝ)^2 := pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left ht zero_le_two) 2
      _ = _ := by norm_num
  rw [capField,trim,smoothTransition.one_of_one_le (by norm_num; linarith only [hs]),mul_one]

theorem weight_floor (hΔ : Δ ∈ Ioo (0:ℝ) 1) (hx : radius x^2 ≤ 64) :
    1 ≤ 5000 * Sphere.weight (3-Δ) x := by
  have hv : denominator x ≤ 17 := by unfold denominator; linarith only [hx]
  have hd : 0 < 3-Δ := by linarith only [hΔ.2]
  change 1 ≤ 5000 * (denominator x)^(-(3-Δ))
  rw [rpow_neg (denominator_pos x).le,← div_eq_mul_inv,le_div_iff₀
    (rpow_pos_of_pos (denominator_pos x) _),one_mul]
  calc
    _ ≤ (17:ℝ)^(3-Δ) := rpow_le_rpow (denominator_pos x).le hv hd.le
    _ ≤ (17:ℝ)^(3:ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) (sub_le_self _ hΔ.1.le)
    _ ≤ 5000 := by norm_num

theorem capField_floor (hΔ : Δ ∈ Ioo (0:ℝ) 1) (hr : 0 < r) (hr' : r ≤ 1)
    (hT : 0 ≤ T) (hx : ‖x‖ ≤ 3*r) :
    T/5000 ≤ capField Δ T r x := by
  rw [capField_near hr hx]
  have hh : radius x ≤ 8 := by
    linarith only [Collision.Ring.radius_le_two_norm x,hx,hr']
  have hs : radius x ^ 2 ≤ 64 := by
    exact (pow_le_pow_left₀ (show 0 ≤ radius x from Real.sqrt_nonneg _) hh 2).trans (by norm_num)
  have h := mul_le_mul_of_nonneg_left (weight_floor hΔ hs) hT
  linarith only [h]

theorem capField_scaled (hΔ : Δ ∈ Ioo (0:ℝ) 1) (hT : 0 ≤ T) (hr : 0 < r) :
    Upper (3-Δ) (5000 * (T * r^(3-Δ))) (dilated Δ r⁻¹ (capField Δ T r)) := by
  have hd : Δ ≤ 3 := by linarith only [hΔ.2]
  have h := dilated_upper (inv_pos.mpr hr) hd hT (capField_upper hT Δ r)
  refine ⟨h.smooth,h.nonneg,fun x => ?_⟩
  rw [dilated,inv_inv,capField,inv_smul_smul₀ hr.ne',inv_rpow hr.le,
    ← rpow_neg hr.le,neg_sub]
  by_cases hx : radius x^2 ≤ 64
  · have h₁ := mul_le_of_le_one_right
      (mul_nonneg hT (Sphere.weight_pos (3-Δ) (r • x)).le) (trim_le 63 x)
    have h₂ := h₁.trans (mul_le_of_le_one_right hT (Sphere.weight_le (sub_nonneg.mpr hd) _))
    refine (mul_le_mul_of_nonneg_left h₂ (rpow_pos_of_pos hr (3-Δ)).le).trans ?_
    have hw := mul_le_mul_of_nonneg_left (weight_floor hΔ hx)
      (mul_nonneg hT (rpow_pos_of_pos hr (3-Δ)).le)
    linarith only [hw]
  have hz : trim 63 x = 0 := by
    apply smoothTransition.zero_of_nonpos
    norm_num
    linarith only [hx]
  rw [hz,mul_zero,mul_zero]
  exact mul_nonneg (by positivity) (Sphere.weight_pos _ _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong
end
