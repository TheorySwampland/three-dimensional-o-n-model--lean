module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Flux.Triangle
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! Second-order expansion in the velocity, with one fewer power in
its derivative. Both estimates are obtained by the mean value theorem
on the very same closed ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Flux

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff
open Matrix


variable {v : Point 2 → Point 2} {o x : Point 2} {r C : ℝ}

def hessian (v : Point 2 → Point 2) : Point 2 → Point 2 →L[ℝ] Point 2 →L[ℝ] Point 2 := fderiv ℝ (fderiv ℝ v)

def affine (v : Point 2 → Point 2) (o x : Point 2) : Point 2 :=
  v o + fderiv ℝ v o (x - o)

def quadratic (v : Point 2 → Point 2) (o x : Point 2) : Point 2 :=
  (1/2 : ℝ) • hessian v o (x - o) (x - o)

def remainder (v : Point 2 → Point 2) (o x : Point 2) : Point 2 :=
  v x - affine v o x - quadratic v o x

theorem affine_derivative (v : Point 2 → Point 2) (o x : Point 2) :
    HasFDerivAt (affine v o) (fderiv ℝ v o) x :=
  (((fderiv ℝ v o).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const o)).const_add (v o))

theorem quadratic_derivative (hv : ContDiff ℝ ∞ v) (o x : Point 2) :
    HasFDerivAt (quadratic v o) (hessian v o (x - o)) x := by
  have hs : IsSymmSndFDerivAt ℝ v o :=
    hv.contDiffAt.isSymmSndFDerivAt (by simp)
  have ha := (hasFDerivAt_id (𝕜 := ℝ) x).sub_const o
  have hb := ((hessian v o).hasFDerivAt.comp x ha).clm_apply ha
  convert hb.const_smul (1 / 2 : ℝ) using 1
  · rfl
  ext1 t
  change hessian v o (x-o) t = (1 / 2 : ℝ) • (hessian v o (x-o) t + hessian v o t (x-o))
  rw [show hessian v o t (x-o) = hessian v o (x-o) t from hs _ _]
  module

theorem remainder_derivative (hv : ContDiff ℝ ∞ v) (o x : Point 2) :
    HasFDerivAt (remainder v o)
      (fderiv ℝ v x - fderiv ℝ v o - hessian v o (x - o)) x :=
  (((hv.differentiable (by simp) x).hasFDerivAt.sub (affine_derivative v o x)).sub
    (quadratic_derivative hv o x))

private theorem increment_bound {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : Point 2 → F} {D : Point 2 → Point 2 →L[ℝ] F}
    (hg : ∀ y, HasFDerivAt g (D y) y) (h0 : g o = 0)
    (hC : 0 ≤ C) (hd : ∀ y, ‖y - o‖ ≤ r → ‖D y‖ ≤ C) (hx : ‖x - o‖ ≤ r) :
    ‖g x‖ ≤ C * r := by
  have he := (convex_closedBall o r).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => (hg y).differentiableAt)
    (fun y hy => (congrArg norm (hg y).fderiv).trans_le (hd y
      (by rwa [← dist_eq_norm, ← Metric.mem_closedBall])))
    (Metric.mem_closedBall_self ((norm_nonneg _).trans hx))
    (Metric.mem_closedBall.mpr (by rwa [dist_eq_norm] : dist x o ≤ r))
  rw [h0, sub_zero] at he
  exact he.trans (mul_le_mul_of_nonneg_left hx hC)

theorem hessian_smooth (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (hessian v) :=
  (hv.fderiv_right (m := ∞) (by simp)).fderiv_right (by simp)

theorem remainder_derivative_bound (hv : ContDiff ℝ ∞ v) (hC : 0 ≤ C)
    (h₃ : ∀ y, ‖hessian v y - hessian v o‖ ≤ C * ‖y - o‖) (hx : ‖x - o‖ ≤ r) :
    ‖fderiv ℝ (remainder v o) x‖ ≤ C * r ^ 2 := by
  let g (t : Point 2) := fderiv ℝ v t - fderiv ℝ v o - hessian v o (t-o)
  have he (t : Point 2) : HasFDerivAt g (hessian v t - hessian v o) t := by
    have hh := ((hv.fderiv_right (m := ∞) (by simp)).differentiable (by simp) t).hasFDerivAt
    exact (hh.sub_const _).sub
      ((hessian v o).hasFDerivAt.comp t ((hasFDerivAt_id (𝕜 := ℝ) t).sub_const o))
  have hr := (norm_nonneg _).trans hx
  rw [(remainder_derivative hv o x).fderiv, sq, ← mul_assoc]
  exact increment_bound he (by simp [g]) (mul_nonneg hC hr)
    (fun y hy => (h₃ y).trans (mul_le_mul_of_nonneg_left hy hC)) hx

theorem remainder_bound (hv : ContDiff ℝ ∞ v) (hC : 0 ≤ C)
    (h₃ : ∀ y, ‖hessian v y - hessian v o‖ ≤ C * ‖y - o‖) (hx : ‖x - o‖ ≤ r) :
    ‖remainder v o x‖ ≤ C * r ^ 3 := by
  rw [show r ^ 3 = r ^ 2 * r from pow_succ r 2, ← mul_assoc]
  exact increment_bound (remainder_derivative hv o) (by simp [remainder, affine, quadratic])
    (by positivity) (fun y hy => (congrArg norm (remainder_derivative hv o y).fderiv).symm.trans_le
      (remainder_derivative_bound hv hC h₃ hy)) hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Flux
end
