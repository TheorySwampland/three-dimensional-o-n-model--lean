module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Port.Tests
import Mathlib.Tactic.Linarith

/-! The part of the middle disk missed by both neighbors lies in the two quadratic tip patches. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Port

open Set Real Metric Biarc
open Tip (east northward altitude)
open Bow.Shoulder (axis axis_dot)
open Latitude (belt widths)
open scoped RealInnerProductSpace Pointwise

variable {w d s t a b c r u v θ j m q : ℝ} {x y : Space} {z p : ℂ}

theorem missing (hx : ‖x‖ = 1) (hw : w ∈ tiny) (hd : 0 < d) (hd' : d ≤ w)
    (hb : cos r < altitude 0 0 x) (h₁ : altitude d π x ≤ cos r)
    (h₂ : altitude d 0 x ≤ cos r) : Shade 0 (π/2) r w x := by
  simp only [altitude,east,cos_pi,sin_pi,cos_zero,sin_zero,zero_mul,one_mul,add_zero,
    neg_one_mul,mul_neg] at hb h₁ h₂
  have hi := mul_le_mul (small_cos ((abs_of_pos hd).trans_le hd'))
    ((component x 0).trans_eq hx) (abs_nonneg _) (sq_nonneg w)
  rw [← abs_mul,mul_one,abs_le] at hi
  have hh := (trig (show d ∈ tiny from ⟨hd,hd'.trans hw.2⟩)).1
  have hj := mul_le_mul (small_cos (show |d| ≤ d from (abs_of_pos hd).le))
    ((component x 0).trans_eq hx) (abs_nonneg _) (sq_nonneg d)
  rw [← abs_mul,mul_one,abs_le] at hj
  constructor
  · rw [altitude,cos_zero,sin_zero,one_mul,zero_mul,add_zero,abs_le]
    constructor <;> linarith only [hb,h₁,h₂,hi.1,sq_nonneg w]
  rw [northward,cos_pi_div_two,sin_pi_div_two,zero_mul,one_mul,zero_sub,abs_neg]
  have he : sin d*|x 1| ≤ d^2 := by
    rcases le_total 0 (x 1) with hp|hp
    · rw [abs_of_nonneg hp]
      linarith only [h₂,hj.1,hb]
    rw [abs_of_nonpos hp]
    linarith only [h₁,hj.1,hb]
  apply le_of_mul_le_mul_left _ hd
  linarith only [he,mul_le_mul_of_nonneg_right hh (abs_nonneg (x 1)),
    mul_le_mul_of_nonneg_left hd' hd.le,sq_nonneg d]

theorem middle_cap (hw : w ∈ tiny) (hd : 0 < d) (hd' : d ≤ w)
    (hz : ¬Shade 0 (π/2) r w (stereo (orbit (θ,r) • z)))
    (hb : z ∈ Bow.cap (θ,r) 0 0) : z ∈ Bow.join (θ,r) d π 0 := by
  by_contra hn
  rw [Bow.join,mem_union,cap_test,cap_test,not_or,not_lt,not_lt] at hn
  exact hz (missing (stereo_unit _) hw hd hd' ((cap_test ..).mp hb) hn.1 hn.2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Port
end
