module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Boost.Collar.Time
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The time shift and radius of the image of the half disk have an exact sum, leaving the required collar. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Boost.Collar

open Real (exp log)

variable {b t K : ℝ}

def width (b : ℝ) := log (1-b^2) + log (1/2) - log (1-(b/2)^2)

def offset (b : ℝ) := b + exp (width b) * (-(b/2))

theorem half_lt (hb : |b| < 1) : |b/2| < 1 := by
  rw [abs_div,abs_of_pos (show (0:ℝ) < 2 from two_pos)]
  linarith

theorem square (hb : |b| < 1) : 0 < 1-b^2 := by
  rw [← one_pow 2,sq_sub_sq]
  exact mul_pos (by linarith only [(abs_lt.mp hb).1]) (sub_pos.mpr (abs_lt.mp hb).2)

theorem size (hb : |b| < 1) : exp (width b) = 2*(1-b^2)/(4-b^2) := by
  have h₁ := square hb
  have h₂ := square (half_lt hb)
  have h₃ : 0 < 4-b^2 := by linarith
  rw [width,Real.exp_sub,Real.exp_add,Real.exp_log h₁,Real.exp_log (half_pos one_pos),
    Real.exp_log h₂]
  rw [div_eq_div_iff h₂.ne' h₃.ne']
  ring

theorem total (hb : |b| < 1) :
    exp (width b) + |offset b| = 1-(1-|b|)/(2+|b|) := by
  have h₁ := square hb
  have h₂ : 0 < 4-b^2 := by linarith
  have h₃ : offset b = 3*b/(4-b^2) := by
    rw [offset,size hb]
    field_simp
    ring
  rw [size hb,h₃,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3),abs_of_pos h₂]
  have h₄ : 0 < 2+|b| := by positivity
  field_simp
  rw [← sq_abs b]
  ring

theorem fits (hb : |b| < 1) (ht : |angle b| ≤ K+2) :
    exp (width b) + |offset b| ≤ 1-gap K := by
  rw [total hb]
  exact sub_le_sub_left (distance hb ht) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Boost.Collar
end
