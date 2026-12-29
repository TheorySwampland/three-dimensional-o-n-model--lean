module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Plane.Convergence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral.Laplace
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Calculus.MeanValue

/-! The open-half-plane exponentials and their difference quotients
on the power-law reference spectrum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Plane

open Filter MeasureTheory Spectral
open scoped Topology

abbrev H (q : ℝ) := Lp ℂ 2 (weight q)

def point (z : ℂ) (x : ℝ) := Complex.exp (-(z * x))

def tangent (z : ℂ) (x : ℝ) := point z x * (-x : ℂ)

variable {z w : ℂ} {x q r : ℝ}

theorem point_norm (z : ℂ) (x : ℝ) : ‖point z x‖ = Real.exp (-(z.re*x)) := by
  simp [point,Complex.norm_exp]

theorem tangent_norm (z : ℂ) (hx : 0 ≤ x) :
    ‖tangent z x‖ = x * Real.exp (-(z.re*x)) := by
  rw [tangent,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx,
    point_norm,mul_comm]

theorem point_deriv (z : ℂ) (x : ℝ) :
    HasDerivAt (fun w => point w x) (tangent z x) z := by
  simpa only [one_mul,tangent,point,Pi.neg_apply] using!
    (((hasDerivAt_id' z).mul_const (x:ℂ)).neg.cexp)

theorem variation (hz : r ≤ z.re) (hw : r ≤ w.re) (hx : 0 ≤ x) :
    ‖point w x - point z x‖ ≤ x * Real.exp (-(r*x)) * ‖w-z‖ := by
  refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y _ => (point_deriv y x).hasDerivWithinAt) ?_ (convex_halfSpace_re_ge r) hz hw
  intro y hy
  rw [tangent_norm y hx]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hy hx))) hx

theorem point_mem (hq : 0 < q) (hz : 0 < z.re) :
    MemLp (point z) 2 (weight q) := by
  have hc : Continuous (point z) := by unfold point; fun_prop
  rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
  refine (exp_integrable hq (mul_pos two_pos hz)).congr (.of_forall fun x => ?_)
  dsimp only
  rw [point_norm,sq,← Real.exp_add]
  congr 1
  ring

theorem tangent_mem (hq : 0 < q) (hz : 0 < z.re) :
    MemLp (tangent z) 2 (weight q) := by
  have hc : Continuous (tangent z) := by unfold tangent point; fun_prop
  rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
  refine (moment_integrable hq (mul_pos two_pos hz) 2).congr ?_
  filter_upwards [positive q] with x hx
  rw [tangent_norm z hx.le,mul_pow,sq (Real.exp _),← Real.exp_add]
  congr 2
  ring

open Classical in
def wave (q : ℝ) (z : ℂ) : H q :=
  if h : MemLp (point z) 2 (weight q) then h.toLp _ else 0

theorem wave_value (hq : 0 < q) (hz : 0 < z.re) :
    ⇑(wave q z) =ᵐ[weight q] point z := by
  rw [wave,dite_eq_left (point_mem hq hz)]
  exact MemLp.coeFn_toLp _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Plane
end
