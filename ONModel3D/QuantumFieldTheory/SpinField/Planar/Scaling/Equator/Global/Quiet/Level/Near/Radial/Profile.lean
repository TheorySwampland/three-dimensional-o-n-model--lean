module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Radial.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Bound
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Regularity is only required at the closed interval of axial
coordinates. The radial and dilation derivatives use bounded
combinations of the profile and its first derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Radial

open Real Set Filter
open QFTInfra.Foundation (Point)
open Critical.Interaction (radius)
open scoped Topology ContDiff

variable {d U c s r x : ℝ} {f : ℝ → ℝ}

def Regular (f : ℝ → ℝ) := ∀ x, |x| ≤ 1 → ContDiffAt ℝ ∞ f x

theorem regular_cap (hc : |c| < 1) (d : ℝ) : Regular (cap d c) := by
  intro x hx
  have hp := (sub_pos.mpr hc).trans_le (denominator_bounds le_rfl hx).1
  exact (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)).rpow_const_of_ne hp.ne'

theorem regular_bridge (hc : |c| < 1) (d s : ℝ) : Regular (bridge d c s) := by
  intro x hx
  exact contDiffAt_const.add ((cut_smooth s).contDiffAt.mul
    ((regular_cap hc d _ hx).sub contDiffAt_const))

theorem Regular.reverse (h : Regular f) : Regular (Near.reverse f) :=
  fun x hx => (h (-x) ((abs_neg _).trans_le hx)).comp x contDiffAt_id.neg

theorem Regular.derivative (h : Regular f) (hx : |x| ≤ 1) :
    HasDerivAt f (deriv f x) x := ((h x hx).differentiableAt (by simp)).hasDerivAt

theorem Regular.continuous_deriv (h : Regular f) (hx : |x| ≤ 1) : ContinuousAt (deriv f) x :=
  ((h x hx).continuousAt_fderiv (by simp)).clm_apply (continuousAt_const (y := (1:ℝ)))

theorem Regular.reverse_deriv (h : Regular f) (hx : |x| ≤ 1) :
    deriv (Near.reverse f) x = -deriv f (-x) := by
  have he := (h.derivative ((abs_neg x).trans_le hx)).comp x (hasDerivAt_id' x).neg
  simpa only [mul_neg_one] using! he.deriv

theorem Regular.bound (h : Regular f) :
    ∃ K : ℝ, 0 < K ∧ ∀ x, |x| ≤ 1 → |f x| ≤ K ∧ |deriv f x| ≤ K := by
  obtain ⟨A,hA⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (show ContinuousOn f (Icc (-1) 1) from fun x hx =>
      (h x (abs_le.mpr hx)).continuousAt.continuousWithinAt)
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (show ContinuousOn (deriv f) (Icc (-1) 1) from fun _ hx =>
      (h.continuous_deriv (abs_le.mpr hx)).continuousWithinAt)
  refine ⟨max 1 (max A B),zero_lt_one.trans_le (le_max_left _ _),fun x hx => ?_⟩
  rw [← Real.norm_eq_abs,← Real.norm_eq_abs]
  exact ⟨(hA x (abs_le.mp hx)).trans ((le_max_left _ _).trans (le_max_right _ _)),
    (hB x (abs_le.mp hx)).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

def raw (d U : ℝ) (f : ℝ → ℝ) (r : ℝ) := U * factor d r * f (z r)

def slope (d U : ℝ) (f : ℝ → ℝ) (r : ℝ) :=
  U * factor d r * (-u r * (d/2 * f (z r) + w r * deriv f (z r)))

def drift (d U : ℝ) (f : ℝ → ℝ) (r : ℝ) :=
  U * factor d r * (u r ^ 2 * deriv f (z r) - d*z r*f (z r))

theorem raw_eq (d U : ℝ) (f : ℝ → ℝ) (x : Point 2) :
    raw d U f (radius x) = radial d U f x := by
  rw [raw,z_axis]
  rfl

theorem Regular.smooth (h : Regular f) (d U : ℝ) : ContDiff ℝ ∞ (radial d U f) := by
  have hf : ContDiff ℝ ∞ (f ∘ axis) :=
    contDiff_iff_contDiffAt.mpr fun x => (h _ (axis_abs x)).comp x axis_smooth.contDiffAt
  exact (contDiff_const.mul (Sphere.smooth_weight d)).mul hf

theorem Regular.raw_deriv (h : Regular f) (d U r : ℝ) :
    HasDerivAt (raw d U f) (slope d U f r) r := by
  refine (((factor_deriv d r).const_mul U).mul ((h.derivative (z_abs r)).comp r
    (z_deriv r))).congr_deriv ?_
  rw [slope,Function.comp_apply]
  ring

theorem Regular.raw_cont (h : Regular f) (d U : ℝ) : Continuous (raw d U f) :=
  continuous_iff_continuousAt.mpr fun r => (h.raw_deriv d U r).continuousAt

theorem Regular.slope_cont (h : Regular f) (d U : ℝ) : Continuous (slope d U f) := by
  have hc : Continuous (f ∘ z) := continuous_iff_continuousAt.mpr fun r =>
    (h _ (z_abs r)).continuousAt.comp z_continuous.continuousAt
  have hg : Continuous (deriv f ∘ z) := continuous_iff_continuousAt.mpr fun r =>
    (h.continuous_deriv (z_abs r)).comp z_continuous.continuousAt
  exact (continuous_const.mul (factor_continuous d)).mul (u_continuous.neg.mul
    ((continuous_const.mul hc).add (w_continuous.mul hg)))

theorem drift_eq (d U : ℝ) (f : ℝ → ℝ) (r : ℝ) :
    drift d U f r = -d * raw d U f r - r * slope d U f r := by
  have hh : r * u r = 2 * (1-z r) := by
    rw [u,z,w,den]
    field_simp
    ring
  have h₁ : u r^2 = r*u r*w r := by rw [u]; ring
  rw [drift,raw,slope,h₁]
  linear_combination -(U * factor d r * d * f (z r)/2) * hh

theorem Regular.drift_cont (h : Regular f) (d U : ℝ) : Continuous (drift d U f) := by
  rw [funext (drift_eq d U f)]
  exact (continuous_const.mul (h.raw_cont _ _)).sub (continuous_id.mul (h.slope_cont _ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Radial
end
