module

public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Tactic.Ring

/-! An injective change of variables on the full differentiability set.
The image may be a proper subset of the coordinate space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Change

open MeasureTheory Set

variable {ι : Type*} [Fintype ι]
local notation "E" => (ι → ℝ)

/-- A measurable injection with nonsingular derivative almost everywhere. -/
structure Motion (T : E → E) : Prop where
  measurable : Measurable T
  injective : Function.Injective T
  deriv : ∀ᵐ z, DifferentiableAt ℝ T z ∧ (fderiv ℝ T z).det ≠ 0

/-- The test after the change of variables, with the log density and the
Jacobian correction. -/
def shifted (T : E → E) (H U : E → ℝ) (z : E) : ℝ :=
  U (T z) + (H (T z) - H z) + Real.log |(fderiv ℝ T z).det|

variable {T : (ι → ℝ) → ι → ℝ} {H U : (ι → ℝ) → ℝ}

theorem measurable_log_det (T : E → E) : Measurable fun z => Real.log |(fderiv ℝ T z).det| :=
  (continuous_abs.measurable.comp
    (ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ T))).log

theorem Motion.measurable_shifted (h : Motion T) (hH : Measurable H) (hU : Measurable U) :
    Measurable (shifted T H U) :=
  ((hU.comp h.measurable).add ((hH.comp h.measurable).sub hH)).add (measurable_log_det T)

theorem Motion.area (h : Motion T) (F : E → ENNReal) :
    (∫⁻ z, ENNReal.ofReal |(fderiv ℝ T z).det| * F (T z)) ≤ ∫⁻ z, F z := by
  let S := {z | DifferentiableAt ℝ T z}
  have hS : MeasurableSet S := measurableSet_of_differentiableAt ℝ T
  have hD (z : E) (hz : z ∈ S) : HasFDerivWithinAt T (fderiv ℝ T z) S z :=
    (show DifferentiableAt ℝ T z from hz).hasFDerivAt.hasFDerivWithinAt
  have hs : ∀ᵐ z, z ∈ S := h.deriv.mono fun _ hz => hz.1
  have he := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS hD h.injective.injOn F
  rw [Measure.restrict_eq_self_of_ae_mem hs] at he
  exact he.symm.trans_le (setLIntegral_le_lintegral _ _)

/-- Exponential moments only decrease after the area correction. -/
theorem Motion.lintegral (h : Motion T) (H U : E → ℝ) :
    (∫⁻ z, ENNReal.ofReal (Real.exp (H z)) * ENNReal.ofReal (Real.exp (shifted T H U z))) ≤
      ∫⁻ z, ENNReal.ofReal (Real.exp (H z)) * ENNReal.ofReal (Real.exp (U z)) := by
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (h.area
    (fun z => ENNReal.ofReal (Real.exp (H z)) * ENNReal.ofReal (Real.exp (U z))))
  filter_upwards [h.deriv] with z hz
  have he : H z + shifted T H U z =
      Real.log |(fderiv ℝ T z).det| + (H (T z) + U (T z)) := by unfold shifted; ring
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, he, Real.exp_add,
    Real.exp_log (abs_pos.mpr hz.2), Real.exp_add, ENNReal.ofReal_mul (abs_nonneg _),
    ENNReal.ofReal_mul (Real.exp_pos _).le]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Change
end
