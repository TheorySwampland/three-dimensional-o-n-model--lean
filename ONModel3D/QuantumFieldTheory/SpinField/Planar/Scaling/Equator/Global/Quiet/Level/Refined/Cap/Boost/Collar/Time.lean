module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Boost.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The hyperbolic coordinate of modular time stays a definite distance from both endpoints on each bounded interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Boost.Collar

open Real (exp log)

variable {b t K : ℝ}

def gap (K : ℝ) := exp (-(K+2))/3

def angle (b : ℝ) := log ((1+b)/(1-b))

theorem positive (K : ℝ) : 0 < gap K := by unfold gap; positivity

theorem small (hK : 0 ≤ K) : gap K ≤ 1/3 :=
  div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr (by linarith)) (by norm_num)

theorem coordinate (t : ℝ) : ∃ b : ℝ, |b| < 1 ∧ angle b = t := by
  have he := Real.exp_pos t
  have hp : 0 < exp t + 1 := by positivity
  refine ⟨(exp t-1)/(exp t+1),abs_lt.mpr ⟨?_,?_⟩,?_⟩
  · rw [lt_div_iff₀ hp]
    linarith
  · rw [div_lt_iff₀ hp]
    linarith
  have hx : (1+(exp t-1)/(exp t+1))/(1-(exp t-1)/(exp t+1)) = exp t := by
    have hh : 0 < 1-(exp t-1)/(exp t+1) :=
      sub_pos.mpr ((div_lt_iff₀ hp).mpr (by linarith))
    rw [div_eq_iff hh.ne']
    field_simp
    ring
  rw [angle,hx,Real.log_exp]

theorem distance (hb : |b| < 1) (ht : |angle b| ≤ K+2) :
    gap K ≤ (1-|b|)/(2+|b|) := by
  have hm := sub_pos.mpr (abs_lt.mp hb).2
  have hp : 0 < 1+b := by linarith only [(abs_lt.mp hb).1]
  have he : exp (angle b) = (1+b)/(1-b) := Real.exp_log (div_pos hp hm)
  have hh : exp (-(K+2)) ≤ 1-|b| := by
    rcases le_total 0 b with h|h
    · refine (Real.exp_le_exp.mpr (neg_le_neg ((le_abs_self _).trans ht))).trans ?_
      rw [Real.exp_neg,he,inv_div,abs_of_nonneg h]
      exact div_le_self hm.le (by linarith)
    refine (Real.exp_le_exp.mpr (neg_le.mpr ((neg_le_abs _).trans ht))).trans ?_
    rw [he,abs_of_nonpos h,sub_neg_eq_add]
    exact div_le_self hp.le (by linarith)
  exact (div_le_div_of_nonneg_right hh (by norm_num : (0:ℝ) ≤ 3)).trans
    (div_le_div_of_nonneg_left (sub_nonneg.mpr hb.le) (by positivity) (by linarith))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Boost.Collar
end
