module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson.Squeeze.Box
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson.Squeeze.Box
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson.Envelope
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM


/-! The spatial dilation and the chart derivative commute inside the smooth parameter strip. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson

open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace Squeeze


noncomputable def row (F : Row) (i j : ℕ) : Row := flow^[j] (axis^[i] F)

variable {δ L a : ℝ} {F : Row}

theorem row_zero (F : Row) (i : ℕ) : row F i 0 = axis^[i] F := rfl

theorem row_succ (F : Row) (i j : ℕ) : row F i (j+1) = flow (row F i j) :=
  Function.iterate_succ_apply' ..

namespace Box

theorem rows (h : Box δ L F) (i j : ℕ) : Box δ L (row F i j) := by
  induction j with
  | zero =>
    rw [row_zero]
    induction i with
    | zero => exact h
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact ih.horizontal
  | succ j ih =>
    rw [row_succ]
    exact ih.dilate

private theorem swap (h : Box δ L F) (ha : |a| < δ) (x : ℝ) :
    axis (space F) (a,x) = space (axis F) (a,x) := by
  have hd := h.regular (a,x) ha
  have hv := (hd.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have he (v w : Plane) :
      dir v (dir w F) (a,x) = fderiv ℝ (fderiv ℝ F) (a,x) v w := by
    unfold dir
    rw [fderiv_clm_apply hv (differentiableAt_const w)]
    simp
  exact (he _ _).trans (((hd.isSymmSndFDerivAt (by simp)).eq _ _).trans (he _ _).symm)

private theorem axis_flow (h : Box δ L F) (ha : |a| < δ) (x : ℝ) :
    axis (flow F) (a,x) = flow (axis F) (a,x) := by
  have hh := ((h.first ha x).fun_add ((h.spatial.first ha x).const_mul x)).neg
  rw [h.swap ha x] at hh
  exact (h.dilate.first ha x).unique hh

theorem advance (h : Box δ L F) (ha : |a| < δ) (i j : ℕ) (x : ℝ) :
    axis (row F i j) (a,x) = row F (i+1) j (a,x) := by
  induction j generalizing x with
  | zero => rw [row_zero,row_zero,Function.iterate_succ_apply']
  | succ j ih =>
    rw [row_succ,row_succ,(h.rows i j).axis_flow ha,flow,flow,ih]
    rw [show space (axis (row F i j)) (a,x) = space (row F (i+1) j) (a,x) by
      exact ((h.rows i j).horizontal.second ha x).unique ((h.rows _ _).second ha x |>.congr_of_eventuallyEq
        (.of_forall ih))]

theorem coordinates (h : Box δ L F) (ha : |a| < δ) (i : ℕ) (x : ℝ) :
    row F i 0 (a,x) = iteratedDeriv i (fun u => F (u,x)) a := by
  induction i generalizing a with
  | zero => rw [iteratedDeriv_zero]; rfl
  | succ i ih =>
    have he : (fun u => row F i 0 (u,x)) =ᶠ[𝓝 a] iteratedDeriv i (fun u => F (u,x)) := by
      filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds ha)] with u hu
      exact ih hu
    rw [iteratedDeriv_succ,← he.deriv_eq,((h.rows i 0).first ha x).deriv,h.advance ha]

end Box

end Squeeze

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson
