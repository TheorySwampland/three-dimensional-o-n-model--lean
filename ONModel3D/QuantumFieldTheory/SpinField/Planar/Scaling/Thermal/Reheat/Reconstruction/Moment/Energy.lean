module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Moment.Hausdorff
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Convert a closed unit-interval moment measure to an energy measure.
The zero endpoint contributes an explicit correction. Its mass
will agree for the two parts of a regular signed sequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Moment

open MeasureTheory Filter

def energy (a : ℝ) (x : Segment) := a - Real.log x.val / Real.log 2

def weight (a : ℝ) (k : ℕ) := ((2:ℝ)^k)^(-a)

theorem weight_pos (a : ℝ) (k : ℕ) : 0 < weight a k :=
  Real.rpow_pos_of_pos (by positivity) _

theorem weight_pow (a : ℝ) (k : ℕ) : weight a k = ((2:ℝ)^(-a))^k := by
  rw [weight,← Real.rpow_natCast_mul zero_le_two, mul_comm (k:ℝ), Real.rpow_mul_natCast zero_le_two]

theorem energy_ge (a : ℝ) (x : Segment) : a ≤ energy a x :=
  le_sub_iff_add_le.mpr (add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos x.property.1 x.property.2)
    (Real.log_nonneg one_le_two)))

theorem measurable_energy (a : ℝ) : Measurable (energy a) := by
  unfold energy
  fun_prop

theorem weight_energy (a : ℝ) (x : Segment) (k : ℕ) :
    weight (energy a x) k = weight a k * (x.val ^ k + (if k = 0 then 0 else 1) * indicator x) := by
  by_cases hx : x.val = 0
  · cases k <;> simp [energy,hx,indicator]
  have hr : (2:ℝ)^(-energy a x) = (2:ℝ)^(-a) * x.val := by
    rw [energy,neg_sub,sub_eq_add_neg,add_comm,Real.rpow_add zero_lt_two]
    exact congrArg (fun t : ℝ => (2:ℝ)^(-a) * t) (Real.rpow_logb zero_lt_two (by norm_num)
      (lt_of_le_of_ne x.property.1 (Ne.symm hx)))
  rw [weight_pow,weight_pow,hr,mul_pow,indicator,ite_eq_right hx,mul_zero,add_zero]

theorem measurable_weight (k : ℕ) : Measurable (fun E => weight E k) :=
  ((Real.continuous_const_rpow (by positivity : (2:ℝ)^k ≠ 0)).comp continuous_neg).measurable

theorem weight_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] {a : ℝ}
    (ha : ∀ᵐ E ∂μ, a ≤ E) (k : ℕ) : Integrable (fun E => weight E k) μ := by
  refine (integrable_const (weight a k)).mono' (measurable_weight k).aestronglyMeasurable ?_
  filter_upwards [ha] with E hE
  rw [Real.norm_of_nonneg (weight_pos E k).le]
  exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two) (neg_le_neg hE)

variable (μ : Measure Segment)

theorem energy_support (a : ℝ) : ∀ᵐ E ∂μ.map (energy a), a ≤ E :=
  (ae_map_iff (measurable_energy a).aemeasurable measurableSet_Ici).mpr
    (Eventually.of_forall (energy_ge a))

theorem energy_mass (a : ℝ) :
    (μ.map (energy a)).real Set.univ = μ.real Set.univ := by
  rw [measureReal_def,measureReal_def,Measure.map_apply (measurable_energy a)
    MeasurableSet.univ,Set.preimage_univ]

variable [IsFiniteMeasure μ]

private theorem integrable_indicator : Integrable indicator μ := by
  have hm : Measurable indicator :=
    Measurable.ite (measurableSet_eq_fun measurable_subtypeVal measurable_const)
      measurable_const measurable_const
  refine (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  by_cases hx : x.val = 0 <;> simp [indicator,hx]

theorem energy_integral (a : ℝ) (k : ℕ) :
    (∫ E, weight E k ∂μ.map (energy a)) =
      weight a k * (moments μ k + (if k = 0 then 0 else 1) * atom μ) := by
  rw [integral_map (measurable_energy a).aemeasurable (measurable_weight k).aestronglyMeasurable]
  simp_rw [weight_energy]
  have hp : Integrable (fun x : Segment => x.val ^ k) μ :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
  unfold moments atom
  rw [integral_const_mul,integral_add hp ((integrable_indicator μ).const_mul _),integral_const_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Moment
end
