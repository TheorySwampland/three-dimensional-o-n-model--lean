module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Chart.Length
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The compact moving source remains in the calibrated logarithmic
window up to the actual outer radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame cut cut_mem cut_zero)
open Critical Motion
open scoped Topology

open Diagonal (active_radius duration time_inside)

variable {u : Ultrafilter ℕ} {P : LengthPair} {F : ℕ → Frame} {w : ℕ → Window}
    {a τ σ : ℕ → ℝ} {t s ε n h d C H R T : ℝ} {x y : Point 2}

variable {v K : ℝ}

theorem Units.logarithm (h : Units t s x v K) (y : Point 2) :
    |lengthLog t s x v y| ≤ log (lengthCost K) + 2 * log (1+‖y‖) := by
  have hc := zero_lt_one.trans_le (lengthCost_one h.one)
  have hy : 0 < 1+‖y‖ := by positivity
  obtain ⟨hl,hu⟩ := h.length y
  have hl' := Real.log_le_log (pow_pos hy 2) hl
  have hu' := Real.log_le_log (exp_pos _) hu
  rw [log_mul hc.ne' (exp_pos _).ne',log_exp,log_pow] at hl'
  rw [log_mul hc.ne' (pow_pos hy _).ne',log_exp,log_pow] at hu'
  push_cast at hl' hu'
  exact abs_le.mpr ⟨by linarith only [hl',log_nonneg (le_add_of_nonneg_right (norm_nonneg y))],hu'⟩

theorem Units.outer_length (h : Units t s x v K) (hy : 1 ≤ ‖y‖) :
    |lengthLog t s x v y| ≤ log (lengthCost K) + 2*log 2 + 3*log ‖y‖ := by
  have he := log_le_log (by positivity : 0 < 1+‖y‖) (by linarith only [hy] : 1+‖y‖ ≤ 2*‖y‖)
  rw [log_mul two_pos.ne' (zero_lt_one.trans_le hy).ne'] at he
  linarith only [h.logarithm y,he,log_nonneg hy]

theorem Units.in_window (h : Units t s x v K) {M : ℝ}
    (hm : 4*(log (lengthCost K) + 2*log 5) ≤ M) (hm' : 0 ≤ M)
    (hd : 0 ≤ d) (hd' : 8*d ≤ 1) (hy : ‖y‖ ≤ 4*exp (d*M)) :
    |lengthLog t s x v y| ≤ M/2 := by
  have he := log_le_log (by positivity : 0 < 1+‖y‖)
    (show 1+‖y‖ ≤ 5*exp (d*M) by
      linarith only [hy,Real.one_le_exp (mul_nonneg hd hm')])
  rw [log_mul (by norm_num : (5:ℝ) ≠ 0) (exp_pos _).ne',log_exp] at he
  linarith only [h.logarithm y,hm,he,mul_le_mul_of_nonneg_right hd' hm']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice
end
