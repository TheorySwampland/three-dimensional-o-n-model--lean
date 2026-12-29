module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.Odd
public import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The two frequency tests for a pair of equal-time products

The even test reads the surviving physical modes. The odd test
vanishes there and has nonzero mass on high positive frequencies. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Frequency

open Filter Complex Metric Set
open scoped Topology

def probe (odd : Bool) : ℂ → ℂ := if odd then rise else peak

def phase (odd : Bool) : ℂ := if odd then -1 else 1

def last (odd : Bool) : ℂ := if odd then mass else 0

theorem probe_zero (odd : Bool) : probe odd 0 = if odd then 0 else 1 := by
  cases odd <;> simp [probe]

theorem probe_neg (odd : Bool) (z : ℂ) :
    probe odd (-z) = phase odd * probe odd z := by
  cases odd <;> simp [probe,phase,rise_neg,peak_neg]

theorem probe_entire (odd : Bool) : Differentiable ℂ (probe odd) := by
  cases odd
  · exact peak_entire
  · exact rise_entire

theorem probe_bound (odd : Bool) (z : ℂ) :
    ‖probe odd z‖ ≤ (mass+1)*Real.exp (3*|z.im|) := by
  cases odd
  · refine (peak_bound z).trans ?_
    exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by norm_num)
      (abs_nonneg z.im))).trans (le_mul_of_one_le_left (Real.exp_pos _).le
        (le_add_of_nonneg_left mass_pos.le))
  · exact rise_bound z

theorem probe_real_bound (odd : Bool) (x : ℝ) : ‖probe odd x‖ ≤ mass+1 := by
  simpa only [ofReal_im,abs_zero,mul_zero,Real.exp_zero,mul_one] using probe_bound odd x

theorem probe_limit (odd : Bool) : Tendsto (fun x : ℝ => probe odd x) atTop (𝓝 (last odd)) := by
  cases odd
  · change Tendsto (fun x : ℝ => peak x) atTop (𝓝 0)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ =>
      norm_nonneg _) ((eventually_gt_atTop 0).mono fun x hx => peak_tail x hx) ?_)
    exact (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).inv_tendsto_atTop
  · exact rise_limit

theorem probe_deriv (odd : Bool) (x : ℝ) :
    ‖deriv (probe odd) (x : ℂ)‖ ≤ (mass+1)*Real.exp 3 := by
  have hm : 0 ≤ mass + 1 := add_nonneg mass_pos.le zero_le_one
  rw [← div_one ((mass+1)*Real.exp 3)]
  refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le zero_lt_one
    (probe_entire odd).diffContOnCl ?_
  intro z hz
  have hi := Complex.abs_im_le_norm (z - x)
  rw [sub_im,ofReal_im,sub_zero,← dist_eq_norm,mem_sphere.mp hz] at hi
  exact (probe_bound odd z).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_of_le_one_right (by norm_num) hi)) hm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Frequency
end
