module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral.Path
import Mathlib.Tactic.Positivity

/-! # The normalized frequency vector and translation of its profile -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral

open MeasureTheory Set

variable {q r : ℝ}

variable {k : ℕ} {C δ a s u : ℝ}

open Filter
open scoped Topology

@[expose] noncomputable def profile (q : ℝ) (F : ℝ → ℝ → ℂ) (a s : ℝ) :=
  Real.exp (q*s/2) • spectral q (F a) s

theorem shifted_bound (k : ℕ) (hC : 0 ≤ C) (hs : |s-u| < 1) {F : ℝ → ℂ}
    (hb : ∀ t, ‖F t‖ ≤ C/(1+Real.exp t)^k) (t : ℝ) :
    ‖F (s+t)‖ ≤ C * Real.exp (|u|+1)^k / (1+Real.exp t)^k := by
  refine (hb _).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_assoc,← mul_pow]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ k) hC
  rw [mul_add,mul_one,← Real.exp_add]
  have hv := (abs_lt.mp hs).1
  exact add_le_add (Real.one_le_exp_iff.mpr (by positivity))
    (Real.exp_le_exp.mpr (by linarith only [hv,neg_le_abs u]))

theorem shifted_eq (hq : 0 < q) (hk : q < 2*(k:ℝ)) (F : ℝ → ℂ)
    (hC : 0 ≤ C) (hF : Continuous F) (hb : ∀ s, ‖F s‖ ≤ C/(1+Real.exp s)^k) (s : ℝ) :
    spectral q F s = spectral q (fun t => F (s+t)) 0 := by
  have hi := shifted_bound k hC (s := s) (u := s) (by simp) hb
  refine Lp.ext ((log_apply hq hk F hF hb s).trans ?_)
  simpa only [zero_add] using (log_apply hq hk (fun t => F (s+t)) (by fun_prop)
    hi 0).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral
