module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Tip.Bottom
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The displacement, projective skew and logarithmic magnification on the positive edge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Tip

open scoped ContDiff

def shift (a b t : ℝ) := offset a b (Real.exp t)

def bend (a b t : ℝ) := skew a b (Real.exp t)

def logRate (a b t : ℝ) := zoom a b (Real.exp t)

variable {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
include ha hb

theorem logRate_eq (t : ℝ) :
    logRate a b t = t - 2 * Real.log (center a b (Real.exp t)) := by
  have hp := Real.exp_pos t
  have hc := center_pos ha hb hp
  rw [logRate,zoom,abs_of_pos hp,Real.log_div hp.ne' (pow_pos hc _).ne',
    Real.log_exp,Real.log_pow,Nat.cast_ofNat]

theorem shift_smooth : ContDiff ℝ ∞ (shift a b) := by
  unfold shift offset
  fun_prop (disch := intros; positivity)

theorem bend_smooth : ContDiff ℝ ∞ (bend a b) := by
  unfold bend skew
  fun_prop (disch := intros; positivity)

theorem logRate_smooth : ContDiff ℝ ∞ (logRate a b) := by
  rw [show logRate a b = _ from funext (logRate_eq ha hb)]
  unfold center
  fun_prop (disch := intros; positivity)

theorem bend_zero : bend a b 0 = 0 := by
  rw [bend,skew,Real.exp_zero,mul_one,div_eq_iff (add_pos ha hb).ne']
  ring

theorem shift_zero : shift a b 0 = 0 := by
  rw [shift,offset,mul_div_assoc]
  change a*b*bend a b 0 = 0
  rw [bend_zero ha hb,mul_zero]

theorem logRate_zero : logRate a b 0 = 0 := by
  simp [logRate_eq ha hb,center,div_self (add_pos ha hb).ne']

theorem bend_deriv : deriv (bend a b) 0 = (a+b)⁻¹ := by
  unfold bend skew
  have ht := ((Real.hasDerivAt_exp 0).sub_const 1).div
    (((Real.hasDerivAt_exp 0).const_mul a).add_const b) (by simp; positivity)
  refine ht.deriv.trans ?_
  simp only [Real.exp_zero,sub_self,zero_mul,sub_zero,one_mul,mul_one]
  field_simp

theorem shift_deriv : deriv (shift a b) 0 = join a b := by
  have he : shift a b = fun t => a*b*bend a b t := by
    funext t
    rw [bend,skew,shift,offset,mul_div_assoc]
  rw [he,deriv_const_mul _ ((bend_smooth ha hb).differentiable (by simp) _),
    bend_deriv ha hb,join,div_eq_mul_inv]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Tip
end
