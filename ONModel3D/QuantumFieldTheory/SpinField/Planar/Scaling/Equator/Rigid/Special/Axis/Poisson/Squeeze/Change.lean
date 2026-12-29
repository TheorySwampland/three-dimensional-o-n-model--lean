module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson.Squeeze.Regular
public import Mathlib.MeasureTheory.Function.JacobianOneDim
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson.Squeeze.Definition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith


/-! The reciprocal chart on its positive branch, for arbitrary Fourier or Laplace factors. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson

open MeasureTheory Set Filter
open scoped Topology ContDiff

variable {a R : ℝ} {g : ℝ → ℝ}

private theorem denom (hR : 0 < R) (ha : |a| ≤ (4*R)⁻¹) {x : ℝ}
    (hx : |x| ≤ R) : 0 < 1+a*x := by
  have h := mul_le_mul ha hx (abs_nonneg _) (by positivity)
  rw [← abs_mul,show (4*R)⁻¹*R = 1/4 by field_simp] at h
  linarith only [h,neg_le_abs (a*x)]

private theorem reverse (a y : ℝ) (hy : 0 < 1-a*y) :
    1 + a * (y/(1-a*y)) = (1-a*y)⁻¹ ∧
    (y/(1-a*y)) / (1 + a * (y/(1-a*y))) = y := by
  have hd : 1 + a*(y/(1-a*y)) = (1-a*y)⁻¹ := by field_simp; ring
  rw [hd]
  exact ⟨rfl, by rw [div_inv_eq_mul,div_mul_cancel₀ _ hy.ne']⟩

theorem squeeze_image (q : ℝ) (hR : 0 < R) (hs : ∀ z, R ≤ |z| → g z = 0)
    (ha : |a| ≤ (4*R)⁻¹) :
    tsupport (squeeze q a g) ⊆ (fun x => x/(1+a*x)) '' Icc (-R) R := by
  have hc : ContinuousOn (fun x => x/(1+a*x)) (Icc (-R) R) :=
    continuousOn_id.div (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
      fun _ hx => (denom hR ha (abs_le.mpr hx)).ne'
  apply closure_minimal _ (isCompact_Icc.image_of_continuousOn hc).isClosed
  intro y hy
  change squeeze q a g y ≠ 0 at hy
  rw [squeeze] at hy
  split at hy
  · rename_i ht
    refine ⟨y/(1-a*y),abs_le.mp (le_of_not_gt fun hu => ?_),(reverse a y ht).2⟩
    exact hy (by rw [hs _ hu.le,mul_zero])
  · exact False.elim (hy rfl)

private theorem chart_value (q : ℝ) (g : ℝ → ℝ) {x : ℝ} (hp : 0 < 1+a*x) :
    |1/(1+a*x)^2| * squeeze q a g (x/(1+a*x)) = g x * (1+a*x)^(-q) := by
  have hm : 1-a*(x/(1+a*x)) = (1+a*x)⁻¹ := by field_simp; ring
  rw [squeeze_pos q g (by rw [hm]; exact inv_pos.mpr hp),hm,div_inv_eq_mul]
  rw [show x / (1+a*x) * (1+a*x) = x from div_mul_cancel₀ _ hp.ne']
  rw [abs_of_pos (by positivity),one_div,← Real.rpow_natCast,← Real.rpow_neg hp.le,
    Real.inv_rpow hp.le, ← Real.rpow_neg hp.le, ← mul_assoc,← Real.rpow_add hp]
  rw [mul_comm (g x)]
  congr 2
  push_cast
  ring

theorem squeeze_change (q : ℝ) (hR : 0 < R) (hs : ∀ z, R ≤ |z| → g z = 0)
    (_hg : Continuous g) (ha : |a| ≤ (4*R)⁻¹) (F : ℝ → ℂ) :
    (∫ y, (squeeze q a g y:ℂ) * F y) =
      ∫ x, (g x:ℂ) * Complex.ofReal ((1+a*x)^(-q)) * F (x/(1+a*x)) := by
  let D := {x : ℝ | 0 < 1+a*x}
  let T (x : ℝ) := x/(1+a*x)
  have hD : MeasurableSet D := measurableSet_lt measurable_const (by fun_prop)
  have hi : InjOn T D := by
    intro x hx y hy h
    change x / (1+a*x) = y / (1+a*y) at h
    rw [div_eq_div_iff (show 0 < 1+a*x from hx).ne' (show 0 < 1+a*y from hy).ne'] at h
    linarith only [h]
  have hd (x : ℝ) (hx : x ∈ D) : HasDerivWithinAt T (1/(1+a*x)^2) D x := by
    have hh := (hasDerivAt_id' x).div
      (((hasDerivAt_id' x).const_mul a).const_add 1) (show 0 < 1+a*x from hx).ne'
    refine (hh.congr_deriv ?_).hasDerivWithinAt
    ring
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := T '' D)
    (f := fun y => (squeeze q a g y:ℂ) * F y) (fun y hy => ?_),
    integral_image_eq_integral_abs_deriv_smul hD hd hi]
  · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := D)
      (f := fun x => (g x:ℂ) * Complex.ofReal ((1+a*x)^(-q)) * F (T x)) (fun x hx => ?_)]
    · refine setIntegral_congr_fun hD fun x hx => ?_
      unfold T
      rw [Complex.real_smul,← mul_assoc,← Complex.ofReal_mul,chart_value q g hx,
        Complex.ofReal_mul]
    · have hh : R ≤ |x| := le_of_not_gt fun ht => hx (denom hR ha ht.le)
      simp only [hs _ hh,Complex.ofReal_zero,zero_mul]
  · have hy' : ¬ 0 < 1-a*y := fun hv =>
      hy ⟨y/(1-a*y), show 0 < 1+a*(y/(1-a*y)) by rw [(reverse a y hv).1]; exact inv_pos.mpr hv, (reverse a y hv).2⟩
    simp [squeeze,hy']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson
