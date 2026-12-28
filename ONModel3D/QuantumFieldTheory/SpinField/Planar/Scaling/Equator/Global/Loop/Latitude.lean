module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Ring

/-! Cancelling the leading strong-source sine term in the three-cap
latitude formula. Integration by parts places the radius derivative
on the test, so uniform control of the cap values suffices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop

open Filter Set
open scoped Topology

open MeasureTheory Real

/-- A normalized joint test of the polar angle and cap radius. -/
structure Weight (η : ℝ × ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 1 η
  compact : HasCompactSupport η
  mass : (∫ z, η z) = 1

/-- The three-cap expression after moving the derivative to the test. -/
def latitude (η : ℝ × ℝ → ℝ) (u : ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  (u (z.1 - z.2) + u (z.1 + z.2)) * η z +
    (2 * sin z.1 * u z.2) * fderiv ℝ η z (0, 1)

variable {η : ℝ × ℝ → ℝ}

private def leading (a c : ℝ) (s : ℝ) := a + c * sin s

private def velocity (a c : ℝ) (z : ℝ × ℝ) :=
  2 * sin z.1 * leading a c z.2

private theorem velocity_deriv (a c : ℝ) (z : ℝ × ℝ) :
    fderiv ℝ (velocity a c) z (0, 1) = 2 * sin z.1 * (c * cos z.2) := by
  have hf : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) z := hasFDerivAt_fst
  have hs : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) z := hasFDerivAt_snd
  have h : HasFDerivAt (velocity a c) _ z :=
    (hf.sin.const_mul 2).mul ((hs.sin.const_mul c).const_add a)
  rw [h.fderiv]
  simp

theorem Weight.integrable_deriv (h : Weight η) :
    Integrable (fun z => fderiv ℝ η z (0, 1)) :=
  ((h.smooth.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
    (h.compact.fderiv_apply ℝ (0, 1))

/-- The constant survives twice, and the coefficient of the sine can
be arbitrary. In particular it can diverge with the source strength. -/
theorem Weight.cancel (h : Weight η) (a c : ℝ) :
    Integrable (latitude η (fun s => a + c * sin s)) ∧
      (∫ z, latitude η (fun s => a + c * sin s) z) = 2 * a := by
  have hv : ContDiff ℝ 1 (velocity a c) := by
    unfold velocity leading
    fun_prop
  let d : ℝ × ℝ := (0, 1)
  have hint : Integrable (fun z => velocity a c z * η z) :=
    (hv.continuous.mul h.smooth.continuous).integrable_of_hasCompactSupport h.compact.mul_left
  have hdc := (hv.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := d))
  have hη := (h.smooth.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := d))
  have h₁ : Integrable (fun z => fderiv ℝ (velocity a c) z d * η z) :=
    (hdc.mul h.smooth.continuous).integrable_of_hasCompactSupport h.compact.mul_left
  have h₂ : Integrable (fun z => velocity a c z * fderiv ℝ η z d) :=
    (hv.continuous.mul hη).integrable_of_hasCompactSupport (h.compact.fderiv_apply ℝ d).mul_left
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hparts := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h₁ h₂ hint
    (fun z _ => hv.differentiable one_ne_zero z) (fun z _ => h.smooth.differentiable one_ne_zero z)
  have he : latitude η (fun s => a + c * sin s) = fun z =>
      2 * a * η z + fderiv ℝ (velocity a c) z d * η z +
        velocity a c z * fderiv ℝ η z d := by
    funext z
    unfold d
    rw [velocity_deriv, latitude, sin_sub, sin_add]
    unfold velocity leading
    ring
  have hc := (integrable_of_integral_eq_one h.mass).const_mul (2 * a)
  have hadd : Integrable (fun z => 2 * a * η z + fderiv ℝ (velocity a c) z d * η z) :=
    hc.add h₁
  rw [he]
  refine ⟨hadd.add h₂, ?_⟩
  rw [integral_add hadd h₂, integral_add hc h₁, hparts, integral_const_mul, h.mass,
    mul_one, add_neg_cancel_right]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop
end
