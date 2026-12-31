module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Wing.Stride
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A geometric upper bound for the weighted prices. The chosen
ratio is close to one, so compare the loss in the scale factor with
the gain in its logarithm before summing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Wing

open Real Set Filter
open Pivot.Tent (angle turn tip chip width arm)

def weight (w : ℝ) := w * log (exp 1/w)

variable {x w L C : ℝ}

theorem weight_formula (hw : 0 < w) : weight w = w*(1-log w) := by
  rw [weight,log_div (exp_pos _).ne' hw.ne',log_exp]

theorem weight_pos (hw : w ∈ Ioc (0:ℝ) 1) : 0 < weight w := by
  rw [weight_formula hw.1]
  exact mul_pos hw.1 (by linarith only [log_nonpos hw.1.le hw.2])

theorem weight_mono (hx : 0 < x) (h : x ≤ w) (hw : w ≤ 1) : weight x ≤ weight w := by
  have hp := hx.trans_le h
  have hh := log_le_sub_one_of_pos (div_pos hp hx)
  rw [log_div hp.ne' hx.ne'] at hh
  have hi := mul_le_mul_of_nonneg_right hh hx.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ hx.ne'] at hi
  rw [weight_formula hx,weight_formula hp]
  linarith only [hi,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h) (log_nonpos hp.le hw)]

def decay := (1+ratio)/2

theorem decay_mem : decay ∈ Ioo (0:ℝ) 1 := by norm_num [decay,ratio]

theorem twice_log (hw : w ∈ Ioc (0:ℝ) (1/10)) : log w ≤ -1 := by
  have hh := log_le_sub_one_of_pos (mul_pos (show 0 < (4:ℝ) by norm_num) hw.1)
  rw [log_mul (by norm_num) hw.1.ne'] at hh
  have hu := log_le_sub_one_of_pos (show (0:ℝ) < 1/4 by norm_num)
  rw [one_div,log_inv] at hu
  linarith only [hw.2,hh,hu]

theorem weight_step (hw : w ∈ Ioc (0:ℝ) (1/10)) :
    weight (w*ratio) ≤ decay*weight w := by
  have hr := ratio_mem.1
  have hh := log_le_sub_one_of_pos (inv_pos.mpr hr)
  rw [log_inv] at hh
  have hi := mul_le_mul_of_nonneg_right hh hr.le
  rw [sub_mul,inv_mul_cancel₀ hr.ne'] at hi
  rw [weight_formula (mul_pos hw.1 hr),weight_formula hw.1,
    log_mul hw.1.ne' hr.ne',decay]
  linarith only [mul_le_mul_of_nonneg_right hi hw.1.le,
    mul_le_mul_of_nonneg_left (twice_log hw)
      (mul_nonneg hw.1.le (sub_nonneg.mpr ratio_mem.2.le))]

theorem weight_series (hx : x < 0) (hw : -x ≤ w) (hu : w ≤ 1/10) (n : ℕ) :
    weight (scale x n) ≤ decay^n*weight w := by
  induction n with
  | zero =>
    rw [pow_zero,one_mul]
    exact weight_mono (scale_pos hx _) ((scale_le hx _).trans hw) (hu.trans (by norm_num))
  | succ n ih =>
    rw [show scale x (n+1) = scale x n * ratio by rw [scale_eq,scale_eq,pow_succ,mul_assoc],
      pow_succ',mul_assoc]
    exact (weight_step ⟨scale_pos hx _,((scale_le hx _).trans hw).trans hu⟩).trans
      (mul_le_mul_of_nonneg_left ih decay_mem.1.le)

theorem tip_log (hL : L ∈ Ioc (0:ℝ) 1) :
    log (exp 1/tip L) ≤ 200*log (exp 1/L) := by
  have hp := hL.1
  rw [log_div (exp_pos _).ne' (by unfold tip chip; positivity),log_exp,
    log_div (exp_pos _).ne' hp.ne',log_exp,tip,chip,log_pow,
    log_div hp.ne' (by norm_num),log_pow]
  norm_num
  linarith only [log_nonpos hp.le hL.2,log_le_sub_one_of_pos (by norm_num : 0 < (10:ℝ))]

theorem basic_bound (hL : L ∈ Ioc (0:ℝ) 1) (hC : 0 ≤ C) :
    basic L C ≤ 10^70*C*weight L := by
  have hi := mul_le_mul_of_nonneg_right (tip_log hL) (mul_nonneg hC hL.1.le)
  have hp := mul_nonneg hC (weight_pos hL).le
  unfold basic angle Pivot.Tent.turn
  unfold weight at hp ⊢
  linarith only [hi,hp]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Wing
end
