module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Power.Label.Primitive
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! At a positive aperture the derivative of the full power average
only involves the value at the upper endpoint and the average itself. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

namespace Power

variable {p s : ℝ} {J : ℝ → ℝ}

private theorem primitive_deriv (hp : 0 < p) (hm : Measurable J)
    (hc : ContinuousAt J (Real.exp s)) (hi : Integrable (fun z => J (Real.exp s * z)) (law p)) :
    HasDerivAt (fun v => ∫ u in (0 : ℝ)..Real.exp v, weighted p J u)
      (p * Real.exp (p * s) * J (Real.exp s)) s := by
  have hw : Measurable (weighted p J) :=
    ((measurable_id.pow_const (p-1)).const_mul p).mul hm
  have hwc : ContinuousAt (weighted p J) (Real.exp s) :=
    (continuousAt_const.mul (continuousAt_id.rpow_const (.inl (Real.exp_pos s).ne'))).mul hc
  have hh := intervalIntegral.integral_hasDerivAt_right (weighted_integrable hp J s hi)
    hw.aestronglyMeasurable.stronglyMeasurableAtFilter hwc
  have he : p * Real.exp (p * s) * J (Real.exp s) =
      weighted p J (Real.exp s) * Real.exp s := by
    rw [weighted, ← exp_power]
    ring
  rw [he]
  exact hh.comp s (Real.hasDerivAt_exp s)

/-- Logarithmic angular derivative. Continuity is only required at
the upper aperture. The lower endpoint can be singular. -/
theorem hasDerivAt_read (hp : 0 < p) (hm : Measurable J)
    (hc : ContinuousAt J (Real.exp s)) (hi : Integrable (fun z => J (Real.exp s * z)) (law p)) :
    HasDerivAt (read p J) (p * (J (Real.exp s) - read p J s)) s := by
  have hd := primitive_deriv hp hm hc hi
  have hh := (((hasDerivAt_id' s).const_mul p).neg.exp).mul hd
  have he : read p J = fun v => Real.exp (-(p * v)) *
      (∫ u in (0 : ℝ)..Real.exp v, weighted p J u) := by
    funext v
    rw [primitive hp, Real.exp_neg, inv_mul_cancel_left₀ (Real.exp_pos _).ne']
  let a := Real.exp (-(p * s))
  have hd' : HasDerivAt (read p J)
      (a * -(p * 1) * (∫ u in (0 : ℝ)..Real.exp s, weighted p J u) +
        a * (p * Real.exp (p * s) * J (Real.exp s))) s :=
    hh.congr_of_eventuallyEq (Eventually.of_forall fun v => congrFun he v)
  convert hd' using 1
  rw [primitive hp]
  unfold a
  rw [Real.exp_neg]
  field_simp
  ring

end Power

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
