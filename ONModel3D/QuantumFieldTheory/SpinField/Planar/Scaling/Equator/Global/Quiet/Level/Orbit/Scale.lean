module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Orbit.Definition
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Power iteration in the absolute thickness of the hemisphere strip.
After one contraction the width is small enough for the fixed-source
bound on a quadratic strip, regardless of the starting length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit

open Set Real

def thickness (s : ℝ) := exp (-(s^16))
def cost (l s : ℝ) := thickness s / l * (1+s^16)
def ratio : ℝ := 1/10^8
def limit : ℝ := 1/10^6
def fraction : ℝ := 1/10^40

structure Scale (l s : ℝ) : Prop where
  length : l ∈ Ioc 0 limit
  one : 1 ≤ s
  thin : thickness s ≤ fraction*l

variable {l w s : ℝ}

theorem ratio_pos : 0 < ratio := by norm_num [ratio]
theorem fraction_pos : 0 < fraction := by norm_num [fraction]
theorem thickness_pos (s : ℝ) : 0 < thickness s := exp_pos _

theorem shrink (s : ℝ) : thickness (16*s) ≤ thickness s * thickness s := by
  rw [thickness,thickness,← exp_add,exp_le_exp,mul_pow]
  linarith only [show 0 ≤ s^16 from by positivity]

theorem cost_eq (l s : ℝ) :
    cost l s = thickness s / l * log (exp 1 / thickness s) := by
  rw [cost,log_div (exp_pos _).ne' (thickness_pos _).ne',log_exp,thickness,log_exp,sub_neg_eq_add]

theorem fit (hl : l ∈ Ioc 0 limit) (hw : w ∈ Ioc 0 (fraction*l)) :
    ∃ s, Scale l s ∧ w = thickness s := by
  have hp := hw.1
  have he : exp 1 ≤ 1/w := by
    rw [le_div_iff₀ hp]
    exact (mul_le_mul exp_one_lt_three.le hw.2 hp.le (by norm_num)).trans
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl.2 fraction_pos.le)
        (by norm_num : (0:ℝ) ≤ 3)).trans (by norm_num [fraction,limit]))
  have hh : 1 ≤ log (1/w) := by simpa only [log_exp] using log_le_log (exp_pos _) he
  let s := log (1/w) ^ (1/16:ℝ)
  have hs : 1 ≤ s := one_le_rpow hh (by norm_num)
  have hs' : s^16 = log (1/w) := by
    unfold s
    rw [← rpow_mul_natCast (zero_le_one.trans hh)]
    norm_num
  have ht : thickness s = w := by
    rw [thickness,hs',exp_neg,exp_log (by positivity),one_div,inv_inv]
  exact ⟨s,⟨hl,hs,ht.trans_le hw.2⟩,ht.symm⟩

namespace Scale

variable (h : Scale l s)
include h

theorem positive : 0 < cost l s := by
  unfold cost
  have := h.length.1
  have := thickness_pos s
  positivity

theorem bound : thickness s ≤ fraction :=
  h.thin.trans (mul_le_of_le_one_right fraction_pos.le
    (h.length.2.trans (by norm_num [limit])))

theorem next : Scale (ratio*l) (16*s) := by
  refine ⟨⟨mul_pos ratio_pos h.length.1,(mul_le_of_le_one_left h.length.1.le
    (by norm_num [ratio])).trans h.length.2⟩,by linarith only [h.one],?_⟩
  rw [mul_left_comm]
  exact (shrink s).trans (mul_le_mul (h.bound.trans (by norm_num [fraction,ratio]))
    h.thin (thickness_pos s).le ratio_pos.le)

theorem drop : 12 * cost (ratio*l) (16*s) ≤ cost l s := by
  have hp := h.length.1
  have hr := ratio_pos
  have hd : 12*16^16*thickness (16*s) ≤ ratio*thickness s := by
    refine (mul_le_mul_of_nonneg_left (shrink s) (by norm_num : (0:ℝ) ≤ 12*16^16)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left h.bound (by norm_num)).trans (by norm_num [fraction,ratio]))
      (thickness_pos _).le
  have ha : 12*thickness (16*s) ≤ ratio*thickness s := by
    linarith only [hd,thickness_pos (16*s)]
  unfold cost
  rw [mul_pow]
  field_simp
  linarith only [ha,mul_le_mul_of_nonneg_right hd (show 0 ≤ s^16 from by positivity)]

theorem reserve_size : Strong.Hinge.Size 1 (1/200) (ratio*l) (16*s/2) := by
  have ht : exp (-((16*s/2)^16)) ≤ thickness s := by
    rw [thickness,exp_le_exp,show 16*s/2 = 8*s by ring,mul_pow]
    linarith only [show 0 ≤ s^16 from by positivity]
  refine ⟨⟨h.next.length.1,h.next.length.2.trans (by norm_num [limit])⟩,
    by linarith only [h.one],ht.trans (h.thin.trans ?_)⟩
  rw [one_mul]
  exact mul_le_mul_of_nonneg_right (by norm_num [fraction,ratio]) h.length.1.le

theorem reserve_width :
    thickness (16*s) ≤ Strong.Hinge.width (ratio*l) (16*s/2) := by
  have ht := h.reserve_size.thin
  rw [one_mul] at ht
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ht (exp_pos _).le)
  rw [thickness,← exp_add,exp_le_exp,div_pow]
  linarith only [show 0 ≤ (16*s)^16 from by positivity]

end Scale
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit
end
