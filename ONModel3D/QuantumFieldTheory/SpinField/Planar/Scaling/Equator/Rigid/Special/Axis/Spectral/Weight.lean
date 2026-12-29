module

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! # The positive frequency reference measure -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral

open MeasureTheory Set

def weight (q : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi (0:ℝ))).withDensity (fun x => ENNReal.ofReal (x^(q-1)))

instance (q : ℝ) : SFinite (weight q) := by unfold weight; infer_instance

theorem measurable_power (q : ℝ) :
    Measurable (fun x : ℝ => ENNReal.ofReal (x^(q-1))) := by fun_prop

theorem positive (q : ℝ) : ∀ᵐ x ∂weight q, 0 < x :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)

theorem integral_weight {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : ℝ) (f : ℝ → E) :
    (∫ x, f x ∂weight q) = ∫ x in Ioi (0:ℝ), x^(q-1) • f x := by
  rw [weight,integral_withDensity_eq_integral_toReal_smul (measurable_power q)
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (mem_Ioi.mp hx).le _)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral
end
