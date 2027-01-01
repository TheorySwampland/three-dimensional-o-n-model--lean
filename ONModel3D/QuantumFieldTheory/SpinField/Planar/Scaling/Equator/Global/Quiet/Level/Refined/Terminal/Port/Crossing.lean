module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Port.Height
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Solve for the exact intersection of the two support rims near either limiting tip. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Port

open Set Real Metric Biarc
open Tip (east northward altitude)
open Bow.Shoulder (axis axis_dot)
open Latitude (belt widths)
open scoped RealInnerProductSpace Pointwise

variable {w d s t a b c r u v θ j m q : ℝ} {x y : Space} {z p : ℂ}

def tiny := Ioc (0:ℝ) (1/10^16)

theorem trig (hw : w ∈ tiny) : w/2 ≤ sin w ∧ w^2 ≤ w/100 := by
  have hh : w ≤ 1/100 := hw.2.trans (by norm_num)
  have ha : w^2 ≤ w/100 := by linarith only [mul_le_mul_of_nonneg_right hh hw.1.le]
  have hb := mul_le_mul ha hh hw.1.le (by linarith only [hw.1])
  exact ⟨by linarith only [hb,sin_ge_sub_cube hw.1.le,hw.1],ha⟩

theorem drop (hr : r ∈ widths) (hw : w ∈ tiny) :
    cos r + 2*w^2 ≤ cos (r-w) ∧ cos (r+w) + 2*w^2 ≤ cos r := by
  have hs := mul_le_mul (Tip.radius_bounds hr).1 (trig hw).1
    (by linarith only [hw.1]) (Latitude.widths_sin hr).le
  have h₁ := mul_le_mul_of_nonneg_left (one_sub_sq_div_two_le_cos (x := w))
    (by linarith only [(Tip.radius_bounds hr).2.2] : 0 ≤ cos r)
  have h₂ := mul_le_mul_of_nonneg_left (cos_le_one w)
    (by linarith only [(Tip.radius_bounds hr).2.2] : 0 ≤ cos r)
  rw [cos_add,cos_sub]
  constructor <;> linarith only [hs,h₁,h₂,hw.1,(trig hw).2,
    mul_le_mul_of_nonneg_right (cos_le_one r) (sq_nonneg w)]

theorem Span.crossing (h : Span d a u w) (hw : w ∈ tiny) (hj : j^2 = 1)
    (hr : r ∈ widths) (s : ℝ) :
    ∃ t : ℝ, |t-(d+j*r)| ≤ w ∧ altitude a (s+u) (axis t s) = cos r ∧
      altitude a (s-u) (axis t s) = cos r := by
  let f (t : ℝ) := altitude a (s+u) (axis (d+j*t) s)
  have hc : Continuous f := by
    unfold f
    simp only [polar]
    fun_prop
  have he : cos r ∈ Icc (f (r+w)) (f (r-w)) :=
    ⟨by unfold f; linarith only [(abs_le.mp (h.height hj (r+w) s)).2,(drop hr hw).2],
      by unfold f; linarith only [(abs_le.mp (h.height hj (r-w) s)).1,(drop hr hw).1]⟩
  obtain ⟨t,ht,hv⟩ := intermediate_value_Icc' (by linarith only [hw.1]) hc.continuousOn he
  refine ⟨d+j*t,?_,hv,(equal ..).trans hv⟩
  rcases sq_eq_one_iff.mp hj with he|he <;> rw [he,abs_le] <;>
    constructor <;> linarith only [ht.1,ht.2]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Port
end
