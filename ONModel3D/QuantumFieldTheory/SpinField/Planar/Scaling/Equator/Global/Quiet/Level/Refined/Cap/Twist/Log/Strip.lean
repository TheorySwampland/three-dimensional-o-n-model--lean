module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Log.Division
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A periodic entire function is constant even at horizontal
growth exp(|Re z|/2). The adjusted quotient is bounded in a
period strip. Its antiperiod forces its constant value to be zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Log

open Complex Metric
open Real (pi)

variable {F : ℂ → ℂ} {B : ℝ} {z : ℂ}
local notation "τ" => (2 * (Real.pi:ℂ) * I : ℂ)

theorem denominator (hx : 1 ≤ |z.re|) :
    Real.exp (z.re/2) * Real.exp (|z.re|/2) ≤ 2*‖exp z - 1‖ := by
  rw [← Real.exp_add]
  have hs := abs_le.mp (abs_norm_sub_norm_le (exp z) 1)
  rw [norm_exp,norm_one] at hs
  rcases le_total 0 z.re with h|h
  · rw [abs_of_nonneg h] at hx ⊢
    rw [add_halves]
    linarith only [hs.2,Real.add_one_le_exp z.re,hx]
  rw [abs_of_nonpos h] at hx ⊢
  rw [show z.re/2 + -z.re/2 = 0 by ring,Real.exp_zero]
  have hh : Real.exp z.re ≤ 1/2 := by
    rw [← neg_neg z.re,Real.exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le two_pos (by linarith only [Real.add_one_le_exp (-z.re),hx])
  linarith only [hh,hs.1]

theorem outside (hx : 1 ≤ |z.re|) (hb : ‖F z‖ ≤ B * Real.exp (|z.re|/2)) :
    ‖tilted F z‖ ≤ 2*(B + ‖F 0‖) := by
  have hd := denominator hx
  have hn : 0 < ‖exp z - 1‖ := by
    have hp : 0 < Real.exp (z.re/2) * Real.exp (|z.re|/2) := by positivity
    linarith only [hp,hd]
  have he := sub_ne_zero.mp (norm_pos_iff.mp hn)
  have hB : 0 ≤ B := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hb) (Real.exp_pos _)
  have hf : ‖F z - F 0‖ ≤ (B+‖F 0‖)*Real.exp (|z.re|/2) := by
    rw [add_mul]
    exact (norm_sub_le ..).trans (add_le_add hb (le_mul_of_one_le_right (norm_nonneg _)
      (Real.one_le_exp (by positivity))))
  rw [tilted,ratio,ite_eq_right he,norm_mul,norm_div,norm_exp,show (z/2).re = z.re/2 by simp,
    ← mul_div_assoc,div_le_iff₀ hn]
  refine (mul_le_mul_of_nonneg_left hf (Real.exp_pos _).le).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hd (add_nonneg hB (norm_nonneg (F 0)))]

theorem rigid (hd : Differentiable ℂ F) (hp : Function.Periodic F τ)
    (hb : ∀ z : ℂ, |z.im| ≤ 2*(2*pi) → ‖F z‖ ≤ B * Real.exp (|z.re|/2)) (z w : ℂ) :
    F z = F w := by
  have hh := holomorphic hd hp
  have hc := (isCompact_closedBall (0:ℂ) (1+2*(2*pi))).image hh.continuous
  obtain ⟨C,hC⟩ := isBounded_iff_forall_norm_le.mp hc.isBounded
  have hl : ∀ u : ℂ, |u.im| ≤ 2*(2*pi) → ‖tilted F u‖ ≤ max C (2*(B+‖F 0‖)) := by
    intro u hu
    by_cases hv : 1 ≤ |u.re|
    · exact (outside hv (hb u hu)).trans (le_max_right ..)
    apply le_trans _ (le_max_left ..)
    refine hC _ ⟨u,?_,rfl⟩
    rw [mem_closedBall,dist_zero_right]
    exact (Complex.norm_le_abs_re_add_abs_im u).trans (add_le_add (le_of_not_ge hv) hu)
  have ht (v : ℂ) : F v = F 0 := by
    by_cases hv : exp v = 1
    · exact root hp hv
    have he := Twist.constant (mul_pos two_pos Real.pi_pos) hh (periodic hp) hl (v+τ) v
    rw [reverse hp] at he
    have hz : tilted F v = 0 := by
      exact (mul_eq_zero.mp (show (2:ℂ) * tilted F v = 0 by
        rw [two_mul]
        exact neg_eq_iff_add_eq_zero.mp he)).resolve_left two_ne_zero
    rw [tilted,ratio,ite_eq_right hv] at hz
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left
      (exp_ne_zero _))).resolve_right (sub_ne_zero.mpr hv))
  exact (ht z).trans (ht w).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Log
end
