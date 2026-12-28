module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Row.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Density
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Bubble
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The strict upper growth exponent for the axial ratio gives
a summable two-point square on the scale of the parent cube. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Row

open NonGaussian Threshold
open Stress.Fixed.Construction.Displacement.Report.White (bubble_le)

variable {ν : Scale.State} {α C : ℝ}

theorem regular (a : Scale.Growth ν α C) (R : ℕ) :
    Charge.Regular (boxSum ν) (3/2+2*α) (C^4) R := by
  intro r hr hR
  have hx : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have hy : 0 < (R:ℝ) := Nat.cast_pos.mpr (hr.trans hR)
  have hc := a.constant_pos
  have hh := (div_le_iff₀ (axial_pos a.free _)).mp (a.magnetic_upper hr hR)
  have he : ((r:ℝ)/R)^(3/2+2*α) =
      ((r:ℝ)/R)^3 * ((R:ℝ)/r)^(3/2-2*α) := by
    rw [show (3:ℝ)/2+2*α = 3-(3/2-2*α) by ring,
      Real.rpow_sub (by positivity),Real.rpow_ofNat,div_eq_mul_inv _ (((r:ℝ)/R)^(3/2-2*α)),
      ← Real.inv_rpow (by positivity),inv_div]
  have hp := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (r:ℝ)^3)
  refine (a.volume hr).2.trans ((mul_le_mul_of_nonneg_left hp hc.le).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (a.volume (hr.trans hR)).1
    (by positivity : 0 ≤ C^3 * ((r:ℝ)/R)^(3/2+2*α)) |>.trans_eq (by ring))
  rw [he]
  exact le_of_eq (by field_simp)

theorem bubble (a : Scale.Growth ν α C) :
    ∃ H : ℝ, 0 < H ∧ ∀ d : ℕ, 1 ≤ d →
      (∑ x ∈ box d, twoPoint ν x ^ 2) ≤ H * (d:ℝ)^3 * axial ν d ^ 2 := by
  have hc := a.constant_pos
  obtain ⟨L,hL,hb⟩ := bubble_le a.free (mul_pos zero_lt_two a.pos)
    (pow_pos hc 4) (regular a)
  refine ⟨L*C^2,by positivity,fun d hd => ?_⟩
  have hv := pow_le_pow_left₀ (boxSum_pos a.free d).le (a.volume hd).2 2
  have hx : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  refine (hb d hd).trans ((mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hv (by positivity)) hL.le).trans_eq ?_)
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Row
