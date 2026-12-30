module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Primitive.Decay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! After the last correction the defect is exponentially small.
A single rough wall comparison suffices for every later radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Primitive

open Real Set

variable {p : Control} {M x r a : ℝ}

theorem Control.room (p : Control) (hM : 0 ≤ M) : 32 * (p.c*M) ≤ M := by
  rw [← mul_assoc,← p.gap_eq]
  exact mul_le_of_le_one_left hM p.gap.2

theorem stop_bound (hM : 0 ≤ M) (hx : x ∈ Icc (-3*(p.c*M)) 0)
    (ha : exp (-M) ≤ a) (hr : r ∈ Ioc 0 p.c) :
    envelope p M x r a ≤ p.reserve * (a * exp (-8*(p.c*M))) := by
  have hp := ((exp_pos _).trans_le ha).le
  have h₀ := mul_nonneg p.rate.le hM
  have he : r * |x| ≤ p.c*M := by
    have hl : |x| ≤ M := by
      rw [abs_of_nonpos hx.2]
      linarith only [hx.1,p.room hM,h₀]
    exact mul_le_mul hr.2 hl (abs_nonneg _) p.rate.le
  have hd : p.δ * (M+x) ≥ 29 * (p.c*M) := by
    have hh := mul_le_of_le_one_left (neg_nonneg.mpr hx.2) p.gap.2
    have hm := congrArg (· * M) p.gap_eq
    linarith only [hx.1,hh,hm]
  have herr : exp (-2*M) ≤ a * exp (-8*(p.c*M)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ha (exp_pos _).le)
    rw [← exp_add,exp_le_exp]
    linarith only [p.room hM,h₀]
  rw [envelope,Control.reserve,add_mul,one_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (by linarith only [he,hd,hx.1,h₀])) hp)
    (mul_le_mul_of_nonneg_left herr (mul_nonneg zero_le_two p.pos.le))

theorem late_budget (hM : 0 ≤ M) (hx : x ≤ p.c*M) (ha : 0 ≤ a)
    (hr : r ∈ Ioc 0 p.c) :
    p.vector * (a * exp (-8*(p.c*M))) ≤ p.vector * budget 4 x r a := by
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr ?_) ha) p.vector_pos.le
  push_cast
  linarith only [hx,mul_nonneg p.rate.le hM,mul_nonneg hr.1.le (abs_nonneg x)]

theorem residual_finish (hM : 0 ≤ M) (ha : a ≤ p.C) :
    p.vector * (a * exp (-8*(p.c*M))) ≤ p.cost * exp (-(p.c*M)) := by
  have h : exp (-8*(p.c*M)) ≤ exp (-(p.c*M)) :=
    exp_le_exp.mpr (by linarith only [mul_nonneg p.rate.le hM])
  have h₁ : p.C * p.vector ≤ p.cost :=
    le_add_of_nonneg_left (mul_nonneg (mul_nonneg p.pos.le (exp_pos _).le) p.scalar_pos.le)
  rw [← mul_assoc,mul_comm p.vector]
  exact mul_le_mul ((mul_le_mul_of_nonneg_right ha p.vector_pos.le).trans h₁) h
    (exp_pos _).le p.cost_pos.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Primitive
