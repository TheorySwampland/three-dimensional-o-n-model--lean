module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.Fold
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Real-axis size and variation of the two analytic windows -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Frequency

open Filter Complex Metric Set
open scoped Topology

theorem fraction_real (x : ℝ) : fraction x = (((1-x)/(1+x) : ℝ) : ℂ) := by
  simp [fraction]

theorem window_real (odd : Bool) (m : ℕ) (x : ℝ) :
    window odd m x = probe odd (((m:ℝ)*((1-x)/(1+x))) : ℝ) := by
  simp only [window,fraction_real,ofReal_mul,ofReal_natCast]

theorem window_real_bound (odd : Bool) (m : ℕ) (x : ℝ) :
    ‖window odd m x‖ ≤ mass+1 := by
  rw [window_real]
  exact probe_real_bound odd _

theorem fraction_deriv {z : ℂ} (h : 1+z ≠ 0) :
    HasDerivAt fraction (-2/(1+z)^2) z := by
  have hd := ((hasDerivAt_id' z).const_sub (1:ℂ)).fun_div
    ((hasDerivAt_id' z).const_add (1:ℂ)) h
  rw [show -(1:ℂ)*(1+z) - (1-z)*1 = -2 by ring] at hd
  exact hd

theorem window_deriv (odd : Bool) (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ‖deriv (window odd m) x‖ ≤ 2*((mass+1)*Real.exp 3)*m := by
  have h : (1:ℂ)+x ≠ 0 := by
    rw [← ofReal_one,← ofReal_add,ofReal_ne_zero]
    exact ne_of_gt (add_pos_of_pos_of_nonneg one_pos hx)
  have hd := ((probe_entire odd _).hasDerivAt.comp (x:ℂ)
    ((fraction_deriv h).const_mul (m:ℂ))).deriv
  change deriv (window odd m) (x:ℂ) = deriv (probe odd) (m * fraction x) *
    (m * (-2/(1+(x:ℂ))^2)) at hd
  rw [hd,norm_mul,norm_mul,norm_natCast,norm_div,norm_neg,Complex.norm_two,norm_pow]
  have hr : 1 ≤ ‖1+(x:ℂ)‖ := by
    rw [← ofReal_one,← ofReal_add,norm_real,Real.norm_eq_abs,
      abs_of_nonneg (add_nonneg zero_le_one hx)]
    exact le_add_of_nonneg_right hx
  rw [fraction_real,← ofReal_natCast m,← ofReal_mul]
  refine (mul_le_mul (probe_deriv odd _) (mul_le_mul_of_nonneg_left
    (div_le_self (by norm_num) (one_le_pow₀ hr)) (Nat.cast_nonneg m))
    (by positivity) (mul_nonneg (add_nonneg mass_pos.le zero_le_one)
      (Real.exp_pos _).le)).trans ?_
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Frequency
end
