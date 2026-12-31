module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Radial.Chart
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A primitive for the inner hemisphere energy at a cap.
The polynomial part differentiates in the axial coordinate. The
remaining cube of the transverse radius is differentiated directly
in the radial coordinate, including at the pole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Charge

open Set Real MeasureTheory
open Radial (w z u)
open scoped Topology

variable {c t : ℝ}

def polynomial (d c t : ℝ) :=
  (-(1-t^2)+(3-d)*c/(3*(1+c)^2)*(1-t)^2*(2+c+(1+2*c)*t))/(1+c*t)^3

def primitive (d c r : ℝ) :=
  polynomial d c (z r) + d/3*(u r/(1+c*z r))^3

def radialPrice (d c r : ℝ) :=
  u r*w r*((2-d*u r)*z r - d*c*(u r-1)*u r^2/(1+c*z r))/(1+c*z r)^3

theorem denominator (hc : |c| < 1) (ht : |t| ≤ 1) : 0 < 1+c*t :=
  (sub_pos.mpr hc).trans_le (denominator_bounds le_rfl ht).1

theorem one_add (hc : |c| < 1) : 0 < 1+c := by linarith only [(abs_lt.mp hc).1]

theorem polynomial_deriv (d : ℝ) (hc : |c| < 1) (ht : |t| ≤ 1) :
    HasDerivAt (polynomial d c) (2*t/(1+c*t)^3+d*c*(1-t^2)/(1+c*t)^4) t := by
  have hp := denominator hc ht
  have hq := one_add hc
  have ht' := hasDerivAt_id' t
  have h₁ := ((ht'.pow 2).const_sub 1).neg
  have h₂ := (((ht'.const_sub 1).pow 2).const_mul ((3-d)*c/(3*(1+c)^2))).mul
    ((ht'.const_mul (1+2*c)).const_add (2+c))
  have h₃ := ((ht'.const_mul c).const_add 1).pow 3
  refine ((h₁.add h₂).div h₃ (pow_ne_zero _ hp.ne')).congr_deriv ?_
  norm_num
  field_simp
  ring

theorem primitive_deriv (d : ℝ) (hc : |c| < 1) (r : ℝ) :
    HasDerivAt (primitive d c) (-radialPrice d c r) r := by
  have hp := denominator hc (Radial.z_abs r)
  have h₁ := (polynomial_deriv d hc (Radial.z_abs r)).comp r (Radial.z_deriv r)
  have h₂ := (Radial.u_deriv r).div (((Radial.z_deriv r).const_mul c).const_add 1) hp.ne'
  refine (h₁.add ((h₂.pow 3).const_mul (d/3))).congr_deriv ?_
  rw [← Radial.u_square]
  unfold radialPrice
  simp only [Nat.cast_ofNat,Nat.reduceSub,Pi.div_apply]
  generalize 1+c*z r = A at hp ⊢
  field_simp
  ring

theorem primitive_zero (d c : ℝ) : primitive d c 0 = 0 := by
  norm_num [primitive,polynomial,z,u,w,Radial.den]

theorem primitive_two (d : ℝ) (hc : |c| < 1) :
    primitive d c 2 = -(3-d)/(3*(1+c)^2) := by
  have hp := one_add hc
  norm_num [primitive,polynomial,z,u,w,Radial.den]
  field_simp
  ring

theorem price_continuous (d : ℝ) (hc : |c| < 1) : Continuous (radialPrice d c) := by
  have h := Radial.z_continuous
  have hu := Radial.u_continuous
  have hw := Radial.w_continuous
  have hp (r : ℝ) := (denominator hc (Radial.z_abs r)).ne'
  have hv (r : ℝ) : (1+c*z r)^3 ≠ 0 := pow_ne_zero _ (hp r)
  unfold radialPrice
  exact ((hu.mul hw).mul (((continuous_const.sub (continuous_const.mul hu)).mul h).sub
    (((continuous_const.mul (hu.sub continuous_const)).mul (hu.pow 2)).div
      (continuous_const.add (continuous_const.mul h)) hp))).div
      ((continuous_const.add (continuous_const.mul h)).pow 3) hv

theorem price_integral (d : ℝ) (hc : |c| < 1) :
    (∫ r in Ioo (0:ℝ) 2, radialPrice d c r) = (3-d)/(3*(1+c)^2) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := 2) (f' := fun r => -radialPrice d c r)
    (fun r _ => primitive_deriv d hc r) ((price_continuous d hc).neg.intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le zero_le_two,integral_neg,primitive_zero,primitive_two d hc,
    sub_zero,neg_div] at h
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact neg_injective h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Charge
end
