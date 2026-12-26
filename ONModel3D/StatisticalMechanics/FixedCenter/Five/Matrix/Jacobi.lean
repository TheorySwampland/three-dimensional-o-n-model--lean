module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Matrix.Derivative
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic

/-! Jacobi's formula on the affine matrix path used for replica mixing. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Linear

open Matrix
open scoped Matrix.Norms.Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ℝ} {M : Matrix ι ι ℝ}

open Polynomial in
theorem hasDerivAt_det_one_add_smul_zero (M : Matrix ι ι ℝ) :
    HasDerivAt (fun t : ℝ => (1 + t • M).det) M.trace 0 := by
  let p := (1 + (X : ℝ[X]) • M.map C).det
  have he (t : ℝ) : (1 + t • M).det = p.eval t := by
    unfold p
    rw [eval_det, matPolyEquiv_eval_eq_map]
    congr 1
    ext i j
    by_cases h : i = j <;> simp [h] <;> exact mul_comm _ _
  simp_rw [he]
  rw [← Matrix.derivative_det_one_add_X_smul]
  exact p.hasDerivAt 0

theorem hasDerivAt_det_one_add_smul (hu : IsUnit (1 + s • M).det) :
    HasDerivAt (fun t : ℝ => (1 + t • M).det)
      ((1 + s • M).det * trace ((1 + s • M)⁻¹ * M)) s := by
  let A := 1 + s • M
  have he (t : ℝ) : (1 + t • M).det = A.det * (1 + (t - s) • (A⁻¹ * M)).det := by
    rw [← det_mul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, mul_nonsing_inv_cancel_left _ _ hu]
    congr 1
    unfold A
    module
  have hd := (hasDerivAt_id' s).sub_const s
  have h : HasDerivAt (fun t : ℝ => (1 + t • (A⁻¹ * M)).det) (trace (A⁻¹ * M)) (s - s) := by
    rw [sub_self]
    exact hasDerivAt_det_one_add_smul_zero _
  have h' := (h.comp s (h := fun x : ℝ => x - s) hd).const_mul A.det
  simp only [Function.comp_def, mul_one, ← he] at h'
  exact h'

theorem hasDerivAt_log_det_one_add_smul (hu : IsUnit (1 + s • M).det) :
    HasDerivAt (fun t : ℝ => Real.log (1 + t • M).det)
      (trace ((1 + s • M)⁻¹ * M)) s := by
  simpa only [mul_div_cancel_left₀ _ hu.ne_zero] using
    (hasDerivAt_det_one_add_smul hu).log hu.ne_zero

theorem hasDerivAt_trace_inv_mul (hu : IsUnit (1 + s • M).det) :
    HasDerivAt (fun t : ℝ => trace ((1 + t • M)⁻¹ * M))
      (-trace (((1 + s • M)⁻¹ * M) * ((1 + s • M)⁻¹ * M))) s := by
  have h : HasDerivAt (fun t : ℝ => 1 + t • M) M s := by
    simpa only [one_smul] using! ((hasDerivAt_id' s).smul_const M).const_add 1
  simpa only [Matrix.neg_mul, Matrix.mul_assoc, trace_neg] using
    hasDerivAt_trace ((hasDerivAt_inv h hu).mul_const M)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Linear
