module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Angle.Axis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! In the doubled-angle parameter the right half-plane maps
inside the strip. The two imaginary rays remain interior, apart
from the puncture. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Angle

open Complex Filter Set
open scoped Classical Topology

def ratio (t : ℂ) := I * ((1-t)/(1+t))

variable {t : ℂ}

theorem add_ne (ht : 0 ≤ t.re) : 1+t ≠ 0 := by
  intro h
  have he := congrArg Complex.re h
  rw [add_re,one_re,zero_re] at he
  linarith

theorem plus_sq (t : ℂ) : normSq (1+t) = 1 + normSq t + 2*t.re := by
  simp only [normSq_apply,add_re,add_im,one_re,one_im]
  ring

theorem ratio_im (t : ℂ) : (ratio t).im = (1-normSq t)/normSq (1+t) := by
  rw [ratio,I_mul_im,Complex.div_re,← add_div]
  refine congrArg (· / normSq (1+t)) ?_
  rw [sub_re,sub_im,add_re,add_im,one_re,one_im,normSq_apply]
  ring

theorem ratio_mem (ht : 0 ≤ t.re) (hn : t ≠ 0) : ratio t ∈ strip := by
  have h₀ := normSq_pos.mpr hn
  have h₁ := normSq_pos.mpr (add_ne ht)
  change |(ratio t).im| < 1
  rw [ratio_im,abs_div,abs_of_pos h₁,div_lt_one h₁,plus_sq,abs_lt]
  constructor <;> linarith

theorem ratio_analytic (ha : 1+t ≠ 0) : AnalyticAt ℂ ratio t := by
  unfold ratio
  exact analyticAt_const.mul ((analyticAt_const.sub analyticAt_id).div
    (analyticAt_const.add analyticAt_id) ha)

theorem ratio_weight (ha : 1+t ≠ 0) : 1+(ratio t)^2 = 4*t/(1+t)^2 := by
  rw [ratio,mul_pow,I_sq,div_pow]
  field_simp
  ring

theorem ratio_neg (t : ℂ) : ratio (-t) = -(ratio t)⁻¹ := by
  simp only [ratio,sub_neg_eq_add,← sub_eq_add_neg,mul_inv,inv_div,inv_I,neg_mul,neg_neg]

theorem ratio_inv (ht : t ≠ 0) (ha : 1+t ≠ 0) : ratio t⁻¹ = -ratio t := by
  rw [ratio,ratio,← mul_neg]
  congr 1
  have hb : 1+t⁻¹ ≠ 0 := by
    rw [show 1+t⁻¹ = (1+t)/t by field_simp; ring]
    exact div_ne_zero ha ht
  rw [← neg_div,div_eq_div_iff hb ha]
  field_simp
  ring

theorem ratio_I : ratio I = 1 := by
  rw [ratio,← mul_div_assoc]
  have hi : 1+I ≠ 0 := add_ne (by simp)
  rw [div_eq_one_iff_eq hi,mul_sub,mul_one,I_mul_I]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Angle
end
