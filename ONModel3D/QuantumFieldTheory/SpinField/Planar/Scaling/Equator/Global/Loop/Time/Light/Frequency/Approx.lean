module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.Taylor.Error
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Transfer polynomials and their approximation on a neighborhood of the spectrum -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Frequency

open Filter Complex Metric Set
open scoped Topology

def test (odd : Bool) (m : ℕ) : Polynomial ℂ := series (window odd m) (100*m)

theorem test_degree (odd : Bool) (m : ℕ) : (test odd m).natDegree ≤ 100*m :=
  series_degree _ _

theorem test_one (odd : Bool) (m : ℕ) :
    (test odd m).eval 1 = if odd then 0 else 1 := by
  rw [test,series_eval,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos _))]
  · simp [window,fraction,probe_zero]
  · intro i _ hi
    rw [sub_self,zero_pow hi,mul_zero]

theorem test_error (odd : Bool) (m : ℕ) {z : ℂ} (hz : ‖z-1‖ ≤ 5/4) :
    ‖(test odd m).eval z - window odd m z‖ ≤ 6*(mass+1)*Real.exp (-m) :=
  (series_error (window_regular odd m) (window_circle odd m) _ hz).trans (remainder_bound m)

theorem real_near {x : ℝ} (hx : x ∈ Icc (0:ℝ) (4/3)) : ‖(x:ℂ)-1‖ ≤ 1 := by
  rw [← ofReal_one,← ofReal_sub,norm_real,Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith only [hx.1],by linarith only [hx.2]⟩

theorem test_real_bound (odd : Bool) (m : ℕ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) (4/3)) :
    ‖(test odd m).eval (x:ℂ)‖ ≤ 7*(mass+1) := by
  have herr := test_error odd m ((real_near hx).trans (by norm_num : (1:ℝ) ≤ 5/4))
  have hp := mass_pos
  have hl := mul_le_of_le_one_right (by positivity : (0:ℝ) ≤ 6*(mass+1))
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg m)))
  refine (norm_le_norm_sub_add _ (window odd m x)).trans ?_
  linarith only [herr,hl,window_real_bound odd m x]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Frequency
end
