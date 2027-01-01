module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Frame.Advance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Frame.Rigid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The sign of the oriented area fixes the positive direction of the
chord coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack

namespace Portal

open Set Real Metric Biarc
open Bow.Fan (Chart Steady Sweep Wide radialSize)
open Latitude (widths belt)
open scoped RealInnerProductSpace

variable {o a b c r t m j E θ R χ ε : ℝ} {g : Chart} {z w k : ℂ}

theorem tangent_bound (hr : r ∈ Icc (48/100:ℝ) (53/100))
    (ha : a ∈ Ioc (0:ℝ) (1/10^6)) (ht : |t-pitch a r| ≤ 1/10^6) : |t| ≤ 10 := by
  have hh := Bow.sin_lower (show r ∈ Icc 0 (π/2) from
    ⟨le_trans (by norm_num) hr.1,by linarith only [hr.2,pi_gt_three]⟩)
  have hs : 1/5 ≤ √(sin r ^ 2 - a^2) := by
    apply Real.le_sqrt (by norm_num) (by
      linarith only [pow_le_pow_left₀ ha.1.le ha.2 2,
        pow_le_pow_left₀ (by norm_num) (by linarith only [hr.1,hh] : (1:ℝ)/5 ≤ sin r) 2]) |>.mpr
    linarith only [pow_le_pow_left₀ ha.1.le ha.2 2,
      pow_le_pow_left₀ (by norm_num) (by linarith only [hr.1,hh] : (6:ℝ)/25 ≤ sin r) 2]
  have hp : |pitch a r| ≤ 5 := by
    have hv := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/5) hs
    rw [pitch,abs_div,abs_of_pos hv,div_le_iff₀ hv]
    linarith only [abs_cos_le_one r,hs]
  linarith only [abs_sub_abs_le_abs_sub t (pitch a r),hp,ht]

theorem ordered {x : Space} {l : ℝ} (ha : a ∈ Ioc (0:ℝ) (1/10^6))
    (ht : |t| ≤ 10) (hm : |m| ≤ 1/10^6) (hχ : 0 < χ)
    (hr : 2/25 ≤ R) (hl : l ∈ Ioc 0 (2*R))
    (hx : ‖x-place a‖ ≤ 2*χ)
    (hg : R^2*χ/8 ≤ ⟪skew (l • triple t (-m) 1) (place a),x⟫) :
    x 1 + a ∈ Icc (χ/1000) (1000*χ) := by
  let h := √(1-a^2)
  have hs : |h| ≤ 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _),Real.sqrt_le_iff]
    exact ⟨zero_le_one,by linarith only [sq_nonneg a]⟩
  have hy : |x 1+a| ≤ 2*χ := by
    have hu := (component (x-place a) 1).trans hx
    rwa [PiLp.sub_apply,place,triple_one,sub_neg_eq_add] at hu
  have hz : |x 2| ≤ 2*χ := by
    have hu := (component (x-place a) 2).trans hx
    rwa [PiLp.sub_apply,place,triple_two,sub_zero] at hu
  have hw : |x 0-h| ≤ 2*χ := (component _ 0).trans hx
  refine ⟨?_,by linarith only [(abs_le.mp hy).2,hχ]⟩
  let u := h*(x 1+a)+a*(x 0-h)+(m*h-t*a)*x 2
  have he : ⟪skew (l • triple t (-m) 1) (place a),x⟫ = l*u := by
    rw [dot,Matrix.vec3_dotProduct]
    simp only [skew_zero,skew_one,skew_two,place,triple_zero,triple_one,triple_two,
      PiLp.smul_apply,smul_eq_mul]
    unfold u h
    ring
  rw [he] at hg
  have hp : 0 < R := lt_of_lt_of_le (by norm_num) hr
  have hu : 0 < u := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hg) hl.1.le
  have h₁ := mul_le_mul_of_nonneg_right hl.2 hu.le
  have h₂ : χ/200 ≤ u := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [hg,h₁,mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ R*χ)]
  have hi : |m*h-t*a| ≤ 11/10^6 := by
    refine (abs_sub ..).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos ha.1]
    linarith only [mul_le_mul hm hs (abs_nonneg _) (by norm_num),
      mul_le_mul ht ha.2 ha.1.le (by norm_num)]
  have hj := mul_le_mul hi hz (abs_nonneg _) (by norm_num)
  have hk := mul_le_mul ha.2 hw (abs_nonneg _) (by norm_num)
  have h₃ : χ/1000 ≤ h*(x 1+a) := by
    unfold u at h₂
    rw [← abs_mul] at hj
    rw [← abs_of_pos ha.1,← abs_mul] at hk
    linarith only [(abs_le.mp hj).2,(abs_le.mp hk).2,h₂,hχ]
  have hv : 0 < x 1+a := pos_of_mul_pos_right
    (lt_of_lt_of_le (by positivity) h₃) (Real.sqrt_nonneg _)
  exact h₃.trans (mul_le_of_le_one_left hv.le (le_of_abs_le hs))

end Portal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack
end
