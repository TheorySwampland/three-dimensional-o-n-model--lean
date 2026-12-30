module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Primitive.Control
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Prices in a logarithmic coordinate. The scalar price loses at most
the fourth power of a step multiplier, leaving two powers to spare in
the scalar comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Primitive

open Real Set

variable {a x y r B : ℝ} {p : Control}

def budget (n : ℕ) (x r a : ℝ) : ℝ := a * exp (-(n:ℝ)*x + r*|x|)

theorem budget_nonneg (n : ℕ) (x r : ℝ) (ha : 0 ≤ a) : 0 ≤ budget n x r a :=
  mul_nonneg ha (exp_pos _).le

theorem budget_eq (n : ℕ) (x a : ℝ) (hr : 0 ≤ r) :
    budget n x r a = a * ((exp x)^n)⁻¹ * max ((exp x)^r) ((exp x)^(-r)) := by
  have h : max ((exp x)^r) ((exp x)^(-r)) = exp (r*|x|) := by
    rw [rpow_def_of_pos (exp_pos _),rpow_def_of_pos (exp_pos _),log_exp,mul_neg,
      ← exp_strictMono.monotone.map_max,← abs_eq_max_neg,abs_mul,abs_of_nonneg hr,mul_comm]
  rw [budget,h,exp_add,neg_mul,exp_neg,exp_natCast_mul,mul_assoc]

theorem budget_scale (x r a : ℝ) : exp x * budget 4 x r a = budget 3 x r a := by
  rw [budget,budget,mul_left_comm,← exp_add]
  push_cast
  congr 2
  ring

private theorem log_weight (hx : x ≤ y) (hr : r ∈ Ioc 0 p.c) :
    r*|x| ≤ r*|y| + (y-x) := by
  have h : |x| ≤ |y| + (y-x) := by
    have h := abs_add_le (x-y) y
    rw [sub_add_cancel,abs_of_nonpos (sub_nonpos.mpr hx)] at h
    linarith only [h]
  have hh := mul_le_mul_of_nonneg_left h hr.1.le
  rw [mul_add] at hh
  exact hh.trans (add_le_add_right (mul_le_of_le_one_left (sub_nonneg.mpr hx) (p.rate_le hr)) _)

theorem budget_step (ha : 0 ≤ a) (hr : r ∈ Ioc 0 p.c) (hx : x ≤ y) :
    budget 3 x r a ≤ exp (4*(y-x)) * budget 3 y r a := by
  rw [budget,budget,mul_left_comm (exp _),← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) ha
  push_cast
  linarith only [log_weight hx hr]

theorem budget_near (ha : 0 ≤ a) (hr : r ∈ Ioc 0 p.c) (hx : x ≤ y) (hy : y-x ≤ p.span) :
    budget 3 x r a ≤ exp (4*p.span) * budget 3 y r a :=
  (budget_step ha hr hx).trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left hy (by norm_num))) (budget_nonneg _ _ _ ha))

theorem budget_decay (ha : 0 ≤ a) (hr : r ∈ Ioc 0 p.c) (hB : B ∈ Icc 4 p.C) (x : ℝ) :
    B^(-6:ℝ) * budget 3 x r a ≤ (1/2) * budget 3 (x + log B) r a := by
  have hb : 1 ≤ B := le_trans (by norm_num) hB.1
  have hp : 0 < B := zero_lt_one.trans_le hb
  have hl := log_nonneg hb
  refine (mul_le_mul_of_nonneg_left (budget_step ha hr (le_add_of_nonneg_right hl))
    (rpow_nonneg hp.le (-6))).trans ?_
  rw [← mul_assoc,add_sub_cancel_left,rpow_def_of_pos hp,← exp_add]
  refine mul_le_mul_of_nonneg_right ?_ (budget_nonneg _ _ _ ha)
  have he : exp (log B * -6 + 4 * log B) ≤ exp (-log B) :=
    exp_le_exp.mpr (by linarith only [hl])
  rw [exp_neg,exp_log hp] at he
  rw [← one_div] at he
  exact he.trans (one_div_le_one_div_of_le two_pos (by linarith only [hB.1]))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Primitive
end
