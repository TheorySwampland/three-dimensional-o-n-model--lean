module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Transformation.Component
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Identify.Unique
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.FieldUnique
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-! Compact two-component tests identify a field law in any real scalar unit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin

open Critical MeasureTheory
open FirstZero.Identify (characteristic continuous_characteristic)

/-- Equality of characteristic readings after multiplying the second field by a scalar. -/
def CharacteristicScale (μ η : FieldLaw 2) (c : ℝ) : Prop :=
  ∀ f : Fin 2 → RealTest, (∀ j, HasCompactSupport ⇑(f j)) →
    (∫ ω, Complex.exp (Complex.I * ((∑ j, ω (componentTest j (f j)) : ℝ) : ℂ)) ∂μ.toMeasure) =
      ∫ ω, Complex.exp (Complex.I * ((c * ∑ j, ω (componentTest j (f j)) : ℝ) : ℂ)) ∂η.toMeasure

theorem scaled_law {μ η : FieldLaw 2} {c : ℝ} (h : CharacteristicScale μ η c) :
    μ = η.map (fun ω => c • ω) := by
  let ρ := η.map (fun ω => c • ω)
  have hχ : characteristic μ = characteristic ρ := by
    refine Continuous.ext_on SchwartzMap.dense_hasCompactSupport
      (continuous_characteristic μ) (continuous_characteristic ρ) ?_
    intro g hg
    let f : Fin 2 → RealTest := fun i => projectTest (N := 2) i g
    have hsum (ω : Field 2) : (∑ i, ω (componentTest i (f i))) = ω g := by
      rw [← map_sum]
      exact congrArg ω (sum_component_project g)
    have he := h f (fun i => hasCompactSupport_projectTest (N := 2) hg i)
    simp only [hsum] at he
    have hm : Continuous (fun ω : Field 2 => Complex.exp ((ω g : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_eval_const g)).mul
        continuous_const)
    unfold characteristic
    rw [show ρ = η.map (fun ω => c • ω) from rfl, ProbabilityMeasure.toMeasure_map,
      integral_map (continuous_const_smul c).measurable.aemeasurable hm.aestronglyMeasurable]
    simpa only [Function.comp_apply, smul_apply, smul_eq_mul, mul_comm Complex.I] using he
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin
end
