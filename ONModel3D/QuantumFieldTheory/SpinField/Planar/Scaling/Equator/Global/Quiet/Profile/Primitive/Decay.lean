module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Primitive.Price
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The defect receives additional decay measured from the first wall.
The errors from successive curls stay below twice the one-step cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Primitive

open Real Set

variable {p : Control} {B M x r a Y : ℝ}

def envelope (p : Control) (M x r a : ℝ) : ℝ :=
  a * exp (-4*x + r*|x| - p.δ*(M+x)) + 2*p.C * exp (-2*M)

theorem initial (p : Control) (M r a : ℝ) :
    budget 4 (-M) r a ≤ envelope p M (-M) r a := by
  have := p.pos
  simp only [budget,envelope,add_neg_cancel,mul_zero,sub_zero,Nat.cast_ofNat]
  exact le_add_of_nonneg_right (by positivity)

private theorem half_le (hB : B ∈ Icc 4 p.C) : B ^ (-4-4*p.δ) ≤ 1/2 := by
  have hb : 1 ≤ B := le_trans (by norm_num) hB.1
  refine (rpow_le_rpow_of_exponent_le hb (show -4-4*p.δ ≤ -1 by
    linarith only [p.gap.1])).trans ?_
  rw [rpow_neg_one,← one_div]
  exact one_div_le_one_div_of_le two_pos (by linarith only [hB.1])

private theorem extra (hB : B ∈ Icc 4 p.C) (hr : r ∈ Ioc 0 p.c) (x : ℝ) :
    r * |x| ≤ r * |x + log B| + p.δ * log B := by
  have hl : 0 ≤ log B := log_nonneg (le_trans (by norm_num) hB.1)
  have hh := abs_add_le (x + log B) (-log B)
  rw [add_neg_cancel_right,abs_neg,abs_of_nonneg hl] at hh
  have hm := mul_le_mul_of_nonneg_left hh hr.1.le
  rw [mul_add] at hm
  exact hm.trans (add_le_add_right
    (mul_le_mul_of_nonneg_right (by linarith only [hr.2,p.gap_eq,p.rate]) hl) _)

theorem decay_step (hB : B ∈ Icc 4 p.C) (ha : 0 ≤ a) (hr : r ∈ Ioc 0 p.c)
    (hy : Y ≤ envelope p M x r a) :
    B ^ (-4-4*p.δ) * Y + p.C * exp (-2*M) ≤ envelope p M (x+log B) r a := by
  have hb : 0 < B := lt_of_lt_of_le (by norm_num) hB.1
  have hl : 0 ≤ log B := log_nonneg (le_trans (by norm_num) hB.1)
  have hh : B ^ (-4-4*p.δ) * (a * exp (-4*x + r*|x| - p.δ*(M+x))) ≤
      a * exp (-4*(x+log B) + r*|x+log B| - p.δ*(M+(x+log B))) := by
    rw [rpow_def_of_pos hb,mul_left_comm,← exp_add]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) ha
    linarith only [extra hB hr x,mul_nonneg p.gap.1.le hl]
  have hh' := mul_le_mul_of_nonneg_right (half_le hB)
    (mul_nonneg (mul_nonneg zero_le_two p.pos.le) (exp_pos (-2*M)).le)
  have hu := mul_le_mul_of_nonneg_left hy (rpow_nonneg hb.le (-4-4*p.δ))
  rw [envelope,mul_add] at hu
  rw [envelope]
  linarith only [hu,hh,hh']

theorem early_budget (hM : 0 ≤ M) (hx : x ∈ Icc (-M) 0) (ha : exp (-M) ≤ a)
    (hr : r ∈ Ioc 0 p.c) : envelope p M x r a ≤ p.vector * budget 4 x r a := by
  have hp := ((exp_pos _).trans_le ha).le
  have hn := budget_nonneg 4 x r hp
  have he : a * exp (-4*x + r*|x| - p.δ*(M+x)) ≤ budget 4 x r a := by
    rw [budget,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (sub_le_self _ (mul_nonneg p.gap.1.le (by linarith only [hx.1])))) hp
  have h₁ : exp (-2*M) ≤ budget 4 x r a := by
    refine (exp_le_exp.mpr (show -2*M ≤ -M by linarith only [hM])).trans (ha.trans ?_)
    refine le_mul_of_one_le_right hp (one_le_exp ?_)
    push_cast
    linarith only [hx.2,mul_nonneg hr.1.le (abs_nonneg x)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right p.reserve_le hn)
  rw [Control.reserve,add_mul,one_mul]
  exact add_le_add he (mul_le_mul_of_nonneg_left h₁ (mul_nonneg zero_le_two p.pos.le))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Primitive
end
