module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Long.Profile
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A frame at a prescribed point of the gnomonic chart.
The horizontal score and the normal deviation determine the
two coordinates in its tangent plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Long

open Real Set Biarc
open scoped RealInnerProductSpace

variable {x u e : ℝ} {f : Frame} {y : Space}

structure Guide (f : Frame) (x u e : ℝ) : Prop where
  short : |x| ≤ 1/2
  low : |u| ≤ 1/2
  hand : f.hand = e
  seat : 1/2 ≤ f.base 1
  back : f.base 0 = -x*f.base 1
  high : f.base 2 = u*f.base 1
  up : 1/2 ≤ f.normal 2
  pole : f.normal 0 = 0
  right : f.normal 1 = -u*f.normal 2

theorem square (y : Space) : ‖y‖^2 = y 0^2 + y 1^2 + y 2^2 := by
  rw [← real_inner_self_eq_norm_sq,dot,Matrix.vec3_dotProduct]
  ring

theorem vector_bound (y : Space) : ‖y‖ ≤ |y 0|+|y 1|+|y 2| := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),square,add_sq,add_sq,sq_abs,sq_abs,sq_abs]
  linarith only [mul_nonneg (abs_nonneg (y 0)) (abs_nonneg (y 1)),
    mul_nonneg (abs_nonneg (y 0)) (abs_nonneg (y 2)),
    mul_nonneg (abs_nonneg (y 1)) (abs_nonneg (y 2))]

theorem make (hx : |x| ≤ 1/2) (hu : |u| ≤ 1/2) (he : e^2 = 1) : ∃ f, Guide f x u e := by
  let a := triple (-x) 1 u
  let b := triple 0 (-u) 1
  have ha : 1 ≤ ‖a‖ := (abs_of_pos one_pos).symm.le.trans (component a 1)
  have hb : 1 ≤ ‖b‖ := (abs_of_pos one_pos).symm.le.trans (component b 2)
  have ha' : 0 < ‖a‖ := zero_lt_one.trans_le ha
  have hb' : 0 < ‖b‖ := zero_lt_one.trans_le hb
  have he' : ⟪a,b⟫ = 0 := by
    simp only [a,b,dot,Matrix.vec3_dotProduct,triple_zero,triple_one,triple_two]
    ring
  let f : Frame := {
    base := ‖a‖⁻¹ • a
    normal := ‖b‖⁻¹ • b
    hand := e
    bb := by rw [real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq]; field_simp
    nn := by rw [real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq]; field_simp
    bn := by rw [real_inner_smul_left,real_inner_smul_right,he',mul_zero,mul_zero]
    hh := he }
  have hA : 1/2 ≤ ‖a‖⁻¹ := by
    rw [← one_div]
    apply one_div_le_one_div_of_le ha'
    refine (vector_bound a).trans ?_
    simp only [a,triple_zero,triple_one,triple_two,abs_neg,abs_one]
    linarith only [hx,hu]
  have hB : 1/2 ≤ ‖b‖⁻¹ := by
    rw [← one_div]
    apply one_div_le_one_div_of_le hb'
    refine (vector_bound b).trans ?_
    simp only [b,triple_zero,triple_one,triple_two,abs_neg,abs_one,abs_zero]
    linarith only [hu]
  refine ⟨f,hx,hu,rfl,?_,?_,?_,?_,?_,?_⟩
  · change 1/2 ≤ ‖a‖⁻¹ * 1
    rwa [mul_one]
  · change ‖a‖⁻¹ * -x = -x*(‖a‖⁻¹*1)
    ring
  · change ‖a‖⁻¹ * u = u*(‖a‖⁻¹*1)
    ring
  · change 1/2 ≤ ‖b‖⁻¹ * 1
    rwa [mul_one]
  · exact mul_zero _
  change ‖b‖⁻¹ * -u = -u*(‖b‖⁻¹*1)
  ring

namespace Guide

variable (h : Guide f x u e)
include h

theorem base_le : f.base 1 ≤ 1 :=
  (abs_of_pos (by linarith only [h.seat] : 0 < f.base 1)).symm.le.trans
    ((component f.base 1).trans_eq f.norm_base)

theorem normal_le : f.normal 2 ≤ 1 :=
  (abs_of_pos (by linarith only [h.up] : 0 < f.normal 2)).symm.le.trans
    ((component f.normal 2).trans_eq f.norm_normal)

theorem anchor : -(3/4:ℝ) ≤ f.base 0 := by
  rw [h.back]
  linarith only [mul_le_mul (le_trans (le_abs_self _) h.short) h.base_le
    (by linarith only [h.seat]) (by norm_num)]

theorem normal (y : Space) : ⟪f.normal,y⟫ = f.normal 2*(y 2-u*y 1) := by
  rw [dot,Matrix.vec3_dotProduct,h.pole,h.right]
  ring

theorem tangent (y : Space) :
    ⟪f.tangent,y⟫ = e*f.normal 2*f.base 1*((1+u^2)*run x y-x*u*(y 2-u*y 1)) := by
  rw [Frame.tangent,real_inner_smul_left,h.hand,dot,Matrix.vec3_dotProduct]
  simp only [skew_zero,skew_one,skew_two,h.pole,h.right,h.back,h.high,run]
  ring

theorem near (hy : 0 < y 1) :
    ‖y-f.base‖ ≤ 2*(|run x y|+|y 2-u*y 1|)+|‖y‖-1| := by
  let t := y 1/f.base 1
  have hf : 0 < f.base 1 := by linarith only [h.seat]
  have ht : 0 < t := div_pos hy hf
  have hi : t*f.base 1 = y 1 := div_mul_cancel₀ _ hf.ne'
  have hb : ‖y-t • f.base‖ ≤ |run x y|+|y 2-u*y 1| := by
    refine (vector_bound _).trans ?_
    simp only [PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,h.back,h.high,hi,sub_self,
      abs_zero,add_zero]
    rw [show y 0-t*(-x*f.base 1) = -run x y by rw [run,mul_left_comm t,hi]; ring,
      abs_neg,mul_left_comm t u,hi]
  have hh := (abs_norm_sub_norm_le y (t • f.base)).trans hb
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht,f.norm_base,mul_one] at hh
  have he : ‖t • f.base-f.base‖ = |t-1| := by
    rw [show t • f.base-f.base = (t-1) • f.base by rw [sub_smul,one_smul],norm_smul,Real.norm_eq_abs,f.norm_base,mul_one]
  refine (norm_sub_le_norm_sub_add_norm_sub y (t • f.base) f.base).trans ?_
  rw [he]
  linarith only [hb,hh,abs_sub_le t ‖y‖ 1,abs_sub_comm t ‖y‖]

end Guide
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Long
end
