module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Shift.Scale
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Change of variables in the positive orthant, with the exact
Jacobian, using nonnegative integrals throughout. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Shift

open MeasureTheory Leaf
open scoped ENNReal

variable {V E : Type}

theorem measurable_pos (E : Type) [Fintype E] : MeasurableSet {T : Side E → ℝ | Pos T} := by
  simp only [Pos, Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)

theorem scale_integral {ι : Type} [Fintype ι] (f : (ι → ℝ) → ℝ≥0∞) {R : ℝ} (hr : 0 < R) :
    ∫⁻ x, ENNReal.ofReal (R ^ Fintype.card ι) * f (R • x) = ∫⁻ x, f x := by
  have hu : 0 < R ^ Fintype.card ι := pow_pos hr _
  have he : ∫⁻ x, f (R • x) = ∫⁻ y, f y ∂Measure.map (fun x : ι → ℝ => R • x) volume :=
    (lintegral_map_equiv f (Homeomorph.smul (isUnit_iff_ne_zero.mpr hr.ne').unit).toMeasurableEquiv).symm
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, he, Measure.map_addHaar_smul _ hr.ne',
    Module.finrank_pi, abs_of_pos (inv_pos.mpr hu), lintegral_smul_measure, smul_eq_mul,
    ← mul_assoc, ← ENNReal.ofReal_mul hu.le, mul_inv_cancel₀ hu.ne', ENNReal.ofReal_one, one_mul]

variable [Fintype V] [Fintype E]

theorem moved_integral (u v : E → V) (α : Side E → ℝ) (s z : ℝ) :
    ∫⁻ T in {T : Side E → ℝ | Pos T}, ENNReal.ofReal (moved u v α s z T) =
      ∫⁻ T in {T : Side E → ℝ | Pos T}, ENNReal.ofReal (density u v α 0 s T) := by
  rw [← lintegral_indicator (measurable_pos E), ← lintegral_indicator (measurable_pos E),
    ← scale_integral ({T : Side E → ℝ | Pos T}.indicator
      fun T => ENNReal.ofReal (density u v α 0 s T)) (Real.exp_pos z)]
  refine lintegral_congr fun T => ?_
  by_cases hT : Pos T
  · rw [Set.indicator_of_mem hT, Set.indicator_of_mem ((pos_scaled T z).mpr hT),
      moved, ENNReal.ofReal_mul (pow_nonneg (Real.exp_pos _).le _)]
  · rw [Set.indicator_of_notMem hT,
      Set.indicator_of_notMem (mt (pos_scaled T z).mp hT), mul_zero]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Shift
end
