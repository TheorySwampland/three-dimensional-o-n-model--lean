module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Germ
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.FieldUnique
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport

/-! Compact probes determine a law with a possibly different local Laplace radius on each line. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Moment

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

variable {μ ν : FieldLaw 2}

private theorem continuous_fourier (μ : FieldLaw 2) (t : ℝ) :
    Continuous (fun f : SpinTest 2 =>
      complexMGF (fun ω : Field 2 => ω f) μ.toMeasure ((t:ℂ)*Complex.I)) := by
  unfold complexMGF
  refine continuous_of_dominated (bound := fun _ => 1) ?_ ?_ (integrable_const 1) ?_
  · intro f
    exact (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_eval_const f)))).aestronglyMeasurable
  · intro f
    filter_upwards with ω
    simp [Complex.norm_exp,Complex.mul_re]
  · filter_upwards with ω
    exact Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp ω.continuous))

theorem compact_unique
    (hμ : ∀ f, 0 ∈ interior (integrableExpSet (fun ω : Field 2 => ω f) μ.toMeasure))
    (hν : ∀ f, 0 ∈ interior (integrableExpSet (fun ω : Field 2 => ω f) ν.toMeasure))
    (he : ∀ f : SpinTest 2, HasCompactSupport ⇑f → ∀ n : ℕ,
      (∫ ω, (ω f)^n ∂μ.toMeasure) = ∫ ω, (ω f)^n ∂ν.toMeasure) :
    μ = ν := by
  apply OrderedPhase.fieldLaw_ext_of_map_eval
  intro f
  apply Measure.ext_of_charFun
  funext t
  have hm : Measurable (fun ω : Field 2 => ω f) := (continuous_eval_const f).measurable
  rw [← complexMGF_mul_I hm.aemeasurable,← complexMGF_mul_I hm.aemeasurable]
  exact congrFun (Continuous.ext_on SchwartzMap.dense_hasCompactSupport
    (continuous_fourier μ t) (continuous_fourier ν t)
    (fun g hg => complex_eq (hμ g) (hν g) (he g hg) t)) f

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Moment
end
