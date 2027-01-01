module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Port.Span
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Compare the endpoint heights with the reference latitude at the meridian and throughout the change. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Port

open Set Real Metric Biarc
open Tip (east northward altitude)
open Bow.Shoulder (axis axis_dot)
open Latitude (belt widths)
open scoped RealInnerProductSpace Pointwise

variable {w d s t a b c r u v θ j m q : ℝ} {x y : Space} {z p : ℂ}

theorem east_le (hx : ‖x‖ = 1) (s : ℝ) : |east s x| ≤ 1 := by
  rw [← sq_le_sq₀ (abs_nonneg _) zero_le_one,sq_abs]
  linarith only [Tip.east_unit s x hx,sq_nonneg (x 0),sq_nonneg (northward s x)]

theorem Span.central (h : Span d a u w) (hx : ‖x‖ = 1) (s : ℝ) :
    |cos a * x 0 + sin a*cos u*east s x - altitude d s x| ≤ 2*w^2 := by
  have ha := mul_le_mul h.axial ((component x 0).trans_eq hx) (abs_nonneg _) (sq_nonneg w)
  have hb := mul_le_mul h.radial (east_le hx s) (abs_nonneg _) (sq_nonneg w)
  rw [← abs_mul,mul_one] at ha hb
  rw [altitude,abs_le]
  constructor <;> linarith only [(abs_le.mp ha).1,(abs_le.mp ha).2,(abs_le.mp hb).1,(abs_le.mp hb).2]

theorem formula (a s u : ℝ) (x : Space) :
    altitude a (s+u) x =
      cos a*x 0 + sin a*cos u*east s x + sin a*sin u*northward s x := by
  rw [altitude,Tip.east_add]
  ring

theorem Span.compare (h : Span d a u w) (hx : ‖x‖ = 1) (s : ℝ) :
    |altitude a (s+u) x - altitude d s x| ≤ 2*w^2+w*|northward s x| := by
  rw [formula,add_sub_right_comm]
  exact (abs_add_le ..).trans (add_le_add (h.central hx s) (by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right h.cross (abs_nonneg _)))

theorem Span.height (h : Span d a u w) (hj : j^2 = 1) (t s : ℝ) :
    |altitude a (s+u) (axis (d+j*t) s) - cos t| ≤ 2*w^2 := by
  have hc := h.compare (axis_norm (d+j*t) s) s
  rwa [axis_meridian,abs_zero,mul_zero,add_zero,step,show d-(d+j*t) = -(j*t) by ring,
    cos_neg,Tip.signed_cos hj] at hc

theorem equal (a s u t : ℝ) :
    altitude a (s-u) (axis t s) = altitude a (s+u) (axis t s) := by
  rw [sub_eq_add_neg,polar,polar,cos_neg]

theorem Span.shaded (h : Span d a u w) (hh : 0 < w) (hx : ‖x‖ = 1)
    (hs : Shade d s r w x) :
    |altitude a (s+u) x - cos r| ≤ 16*w^2 := by
  have h₁ := h.compare hx s
  have h₂ := abs_sub_le (altitude a (s+u) x) (altitude d s x) (cos r)
  linarith only [h₁,h₂,hs.height,mul_le_mul_of_nonneg_left hs.side hh.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Port
end
