module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Bessel.Bound
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Derivatives with respect to the edge strength, and monotonicity of
coefficient ratios. The differential equation of the conditional mean
is the conditional variance identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Bessel

open Filter
open scoped Topology

variable {d : ℝ}

theorem hasDerivAt_log_I (hd : 0 < d) (j : ℕ) :
    HasDerivAt (fun x => Real.log (I x j)) (psi d j / d) d := by
  refine ((hasDerivAt_I hd j).log (I_pos hd j).ne').congr_deriv ?_
  rw [H_eq hd]
  have hp := I_pos hd j
  field_simp

theorem hasDerivAt_log_scale (hd : 0 < d) (j : ℕ) (v : ℝ) :
    HasDerivAt (fun t => Real.log (I (d * Real.exp t) j)) (psi (d * Real.exp v) j) v := by
  have hp := mul_pos hd (Real.exp_pos v)
  exact ((hasDerivAt_log_I hp j).comp v ((Real.hasDerivAt_exp v).const_mul d)).congr_deriv
    (div_mul_cancel₀ _ hp.ne')

theorem hasDerivAt_psi (hd : 0 < d) (j : ℕ) :
    HasDerivAt (fun x => psi x j) (((j : ℝ) ^ 2 + d ^ 2 - psi d j ^ 2) / d) d := by
  have hp := I_pos hd j
  refine (((hasDerivAt_H hd j).fun_div (hasDerivAt_I hd j) hp.ne').congr_deriv
    ?_).congr_of_eventuallyEq ?_
  · rw [H_eq hd]
    field_simp
  · filter_upwards [lt_mem_nhds hd] with x hx
    rw [H_eq hx, mul_div_cancel_left₀ _ (I_pos hx j).ne']

theorem psi_increasing (j : ℕ) : MonotoneOn (fun x => psi x j) (Set.Ioi 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioi _)
    (fun _ hx => (hasDerivAt_psi hx j).continuousAt.continuousWithinAt)
    (fun _ hx => (hasDerivAt_psi (interior_subset hx) j).differentiableAt.differentiableWithinAt) ?_
  intro x hx
  have hp : 0 < x := interior_subset hx
  rw [(hasDerivAt_psi hp j).deriv]
  exact div_nonneg (sub_nonneg.mpr (psi_sq_le hp j)) hp.le

theorem hasDerivAt_ratio (hd : 0 < d) (i j : ℕ) :
    HasDerivAt (fun x => I x i / I x j) (wronskian i j d / d / I d j ^ 2) d := by
  refine ((hasDerivAt_I hd i).fun_div (hasDerivAt_I hd j) (I_pos hd j).ne').congr_deriv ?_
  rw [wronskian]
  ring

theorem ratio_mono {i j : ℕ} (h : j ≤ i) :
    MonotoneOn (fun x => I x i / I x j) (Set.Ioi 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioi _)
    (fun _ hx => (hasDerivAt_ratio hx i j).continuousAt.continuousWithinAt)
    (fun _ hx => (hasDerivAt_ratio (interior_subset hx) i j).differentiableAt.differentiableWithinAt)
    ?_
  intro x hx
  have hp : 0 < x := interior_subset hx
  rw [(hasDerivAt_ratio hp i j).deriv]
  exact div_nonneg (div_nonneg (wronskian_nonneg hp h) hp.le) (sq_nonneg _)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Bessel
end
