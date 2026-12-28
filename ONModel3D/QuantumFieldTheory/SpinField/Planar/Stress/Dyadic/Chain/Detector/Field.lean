module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Detector.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Translation

/-! # Two marked channels of a continuum magnetic table -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain

open QFTInfra.Foundation Matrix

open MeasureTheory ProbabilityTheory Posterior
namespace Detector

open Critical Scaling Scaling.Collision
open OrderedPhase.Wick (axisDerivative)

variable {I : Type} [Fintype I] {μ : FieldLaw 2}

theorem field_window (hm : HasProducts μ) (f : SpinTest 2) :
    Window μ (fun ω => ω f) := by
  refine ⟨(continuous_eval_const f).measurable, fun n => ?_⟩
  simpa only [← abs_pow] using (Shear.Net.Law.integrable_power hm f n).abs

theorem field_translation (hm : HasProducts μ) (T : Shear.Net.Law.Table I) (J : Jet)
    (u v : I × Fin 2) {s : ℝ}
    (hu : J (T.pos u.1) = translation (s • Pi.single 0 1)) (hv : J (T.pos v.1) = 0) :
    Integrable (marked T.pos J μ T.S T.V u v) (joint μ I).toMeasure ∧
    (∫ p, marked T.pos J μ T.S T.V u v p ∂(joint μ I).toMeasure) =
      s * ∫ ω, ω (T.velocity u.1 (0,0) u.2) * ω (T.signal v) ∂μ.toMeasure :=
  position_translation T.pos J (S := T.S) (V := T.V)
    (fun _ => field_window hm _) (fun _ _ _ => field_window hm _) u v hu hv

/-- A positive movement of the center differentiates its test function
with a minus sign. All ordinary channels drop out of the pairing. -/
theorem field_detector (hm : HasProducts μ) (T : Shear.Net.Law.Table I) (J : Jet)
    (u v : I × Fin 2) (w : Response.Test)
    (hu : J (T.pos u.1) = translation (w.speed • Pi.single 0 1)) (hv : J (T.pos v.1) = 0)
    (ha : T.velocity u.1 (0,0) u.2 = -componentTest 0 (axisDerivative 0 w.left))
    (hb : T.signal v = componentTest 0 w.right) :
    Integrable (marked T.pos J μ T.S T.V u v) (joint μ I).toMeasure ∧
    (∫ p, marked T.pos J μ T.S T.V u v p ∂(joint μ I).toMeasure) =
      Response.magneticReading μ w := by
  obtain ⟨hi, he⟩ := field_translation hm T J u v hu hv
  refine ⟨hi, he.trans ?_⟩
  simp only [ha, hb, map_neg, neg_mul, integral_neg, Response.magneticReading, mixedMoment,
    Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_neg]

end Detector

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
