module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Sheet.Map
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring

/-! Identify the light-coordinate rescaling with a rotation followed
by a single signed Lorentz boost on the first axis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Sheet

open Real Set Metric
open scoped ComplexConjugate

variable {u w σ L r : ℝ} {z e : ℂ} {p : ℝ × ℂ}

private theorem signs (hs : |σ| = 1) : σ = 1 ∨ σ = -1 := by
  rcases le_total 0 σ with h|h
  · exact .inl ((abs_of_nonneg h).symm.trans hs)
  exact .inr (neg_eq_iff_eq_neg.mp ((abs_of_nonpos h).symm.trans hs))

theorem time (hs : |σ| = 1) (hw : 0 < w) (e : ℂ) (p : ℝ × ℂ) :
    (boost σ w e p).1 = cosh (σ*log w)*p.1 + sinh (σ*log w)*axial e p := by
  rw [boost_time,plus,minus]
  rcases signs hs with rfl|rfl
  · rw [one_mul (log w),cosh_eq,sinh_eq,exp_neg,exp_log hw]
    ring
  rw [neg_one_mul (log w),cosh_neg,sinh_neg,cosh_eq,sinh_eq,exp_neg,exp_log hw]
  ring

theorem longitudinal (hs : |σ| = 1) (hw : 0 < w) (e : ℂ) (p : ℝ × ℂ) :
    (boost σ w e p).2.re = cosh (σ*log w)*axial e p + sinh (σ*log w)*p.1 := by
  rw [boost_real,plus,minus]
  rcases signs hs with rfl|rfl
  · rw [one_mul (log w),cosh_eq,sinh_eq,exp_neg,exp_log hw]
    ring
  rw [neg_one_mul (log w),cosh_neg,sinh_neg,cosh_eq,sinh_eq,exp_neg,exp_log hw]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Sheet
end
