module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Identify.Definition
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.FieldUnique
import UniqueCFT.Field.MomentDeterminationBound
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-! The characteristic functional on compactly supported vector tests
is determined by moments. Its bounded integrand permits passage to every
Schwartz test without an exponential bound on the approximating family. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Identify

open Filter MeasureTheory

variable {μ η : FieldLaw 2}

private noncomputable def characteristic (μ : FieldLaw 2) (f : SpinTest 2) : ℂ :=
  ∫ ω, Complex.exp ((ω f : ℂ) * Complex.I) ∂μ.toMeasure

private theorem continuous_characteristic (μ : FieldLaw 2) :
    Continuous (characteristic μ) := by
  unfold characteristic
  refine continuous_of_dominated (bound := fun _ => 1) ?_ ?_ (integrable_const 1) ?_
  · intro f
    have hc : Continuous (fun ω : Field 2 => ω f) := continuous_eval_const f
    exact (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp hc).mul continuous_const)).measurable.aestronglyMeasurable
  · exact fun _ => Eventually.of_forall fun _ => (Complex.norm_exp_ofReal_mul_I _).le
  · exact Eventually.of_forall fun ω =>
      Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp ω.continuous).mul continuous_const)

theorem law_eq (he : ∀ f : SpinTest 2, HasCompactSupport (⇑f) → ∀ n : ℕ,
    (∫ ω, (ω f)^n ∂μ.toMeasure) = ∫ ω, (ω f)^n ∂η.toMeasure)
    (hm : ∀ f : SpinTest 2, HasCompactSupport (⇑f) → ∀ t : ℝ,
      Integrable (fun ω => Real.exp |t * ω f|) μ.toMeasure)
    (hn : ∀ f : SpinTest 2, HasCompactSupport (⇑f) → ∀ t : ℝ,
      Integrable (fun ω => Real.exp |t * ω f|) η.toMeasure) :
    μ = η := by
  have hχ : characteristic μ = characteristic η := by
    refine Continuous.ext_on SchwartzMap.dense_hasCompactSupport
      (continuous_characteristic μ) (continuous_characteristic η) ?_
    intro f hf
    have hx : Measurable (fun ω : Field 2 => ω f) := (continuous_eval_const f).measurable
    have hs := UniqueCFT.hasSum_characteristic_of_integrable_exp_abs hx
      (show Integrable (fun ω => Real.exp |ω f|) μ.toMeasure by
        simpa only [one_mul] using hm f hf 1)
    have ht := UniqueCFT.hasSum_characteristic_of_integrable_exp_abs hx
      (show Integrable (fun ω => Real.exp |ω f|) η.toMeasure by
        simpa only [one_mul] using hn f hf 1)
    exact hs.unique (ht.congr_fun fun n => by rw [he f hf n])
  apply OrderedPhase.fieldLaw_ext_of_map_eval
  intro f
  apply Measure.ext_of_charFun
  funext t
  have hg : Continuous (fun x : ℝ => Complex.exp ((t : ℂ) * x * Complex.I)) := by fun_prop
  have hx : Measurable (fun ω : Field 2 => ω f) := (continuous_eval_const f).measurable
  rw [charFun_apply_real, charFun_apply_real,
    integral_map hx.aemeasurable hg.measurable.aestronglyMeasurable,
    integral_map hx.aemeasurable hg.measurable.aestronglyMeasurable]
  simpa only [characteristic, map_smul, smul_eq_mul, Complex.ofReal_mul] using
    congrFun hχ (t • f)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Identify
