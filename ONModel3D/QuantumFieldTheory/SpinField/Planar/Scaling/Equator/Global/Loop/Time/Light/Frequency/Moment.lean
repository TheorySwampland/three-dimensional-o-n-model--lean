module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.Approx
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.Cancel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.Taylor
import Mathlib.Tactic.Linarith

/-! # Exact signed moments and coefficient growth of the two transfer probes -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Frequency

open Filter Complex Metric Set
open scoped Topology

theorem test_cancel (odd : Bool) (m : ℕ) {k : ℕ} (hk : k ≤ 100*m) :
    ∑ j ∈ Finset.range (100*m+1), (test odd m).coeff j * (j:ℂ)^k =
      phase odd * ∑ j ∈ Finset.range (100*m+1), (test odd m).coeff j * (-(j:ℂ))^k :=
  cancel (window_regular odd m) (.of_forall (window_reciprocal odd m)) hk

theorem test_coeff (odd : Bool) (m : ℕ) :
    ∑ j ∈ Finset.range (100*m+1), ‖(test odd m).coeff j‖ ≤
      4*(mass+1)*Real.exp (309*m) :=
  (series_coeff (window_regular odd m) (window_circle odd m) _).trans (growth_bound m)

theorem test_damped (odd : Bool) {m L : ℕ} (hL : 1400*m ≤ L) :
    (3/4)^(L-100*m) * (∑ j ∈ Finset.range (100*m+1), ‖(test odd m).coeff j‖) ≤
      4*(mass+1)*Real.exp (-m) :=
  (mul_le_mul_of_nonneg_left (test_coeff odd m) (by positivity)).trans (damped_growth hL)

theorem test_growth (odd : Bool) {m : ℕ} (hm : 0 < m) :
    ∑ j ∈ Finset.range (100*m+1), ‖(test odd m).coeff j‖ ≤
      (4*(mass+1)*Real.exp 309)^m := by
  have hp := mass_pos
  refine (test_coeff odd m).trans ?_
  rw [mul_pow,← Real.exp_natCast_mul,mul_comm (m:ℝ)]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have h : 1 ≤ 4*(mass+1) := by linarith only [hp]
  simpa only [pow_one] using pow_le_pow_right₀ h hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Frequency
end
