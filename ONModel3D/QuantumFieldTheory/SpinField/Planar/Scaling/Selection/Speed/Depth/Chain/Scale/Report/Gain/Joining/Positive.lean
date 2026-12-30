module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Reflection.Positive
import Mathlib.Probability.Moments.Covariance

/-! A real test and its reflected copy have nonnegative covariance when
they have the same marginal mean. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

open MeasureTheory ProbabilityTheory Reference Reflection
open scoped ComplexConjugate

variable {I : Type} {u v : I → SpinTest 2} {μ : FieldLaw 2}

theorem mirror_mean (hp : Positive μ u v) {X Y : Field 2 → ℝ} (hx : MemLp X 2 μ.toMeasure)
    (hy : MemLp Y 2 μ.toMeasure) (hb : ∀ ω, |X ω| ≤ 1)
    (hf : ∃ F : (I → ℝ) → ℝ, Measurable F ∧ X = F ∘ read u ∧ Y = F ∘ read v)
    (he : ∫ ω, X ω ∂μ.toMeasure = ∫ ω, Y ω ∂μ.toMeasure) :
    (∫ ω, X ω ∂μ.toMeasure)^2 ≤ ∫ ω, X ω * Y ω ∂μ.toMeasure := by
  obtain ⟨F,hF,hu,hv⟩ := hf
  let a := ∫ ω, X ω ∂μ.toMeasure
  let H (x : I → ℝ) : ℂ := ↑(F x - a)
  have hm : Measurable H := Complex.continuous_ofReal.measurable.comp (hF.sub measurable_const)
  have hi : MemLp H 2 (μ.toMeasure.map (read u)) := by
    apply (memLp_map_measure_iff hm.aestronglyMeasurable (measurable_read u).aemeasurable).mpr
    refine MemLp.of_bound (hm.comp (measurable_read u)).aestronglyMeasurable (1 + ‖a‖) ?_
    refine .of_forall fun ω => ?_
    change ‖((F (read u ω) - a : ℝ) : ℂ)‖ ≤ _
    rw [Complex.norm_real]
    exact (norm_sub_le ..).trans (add_le_add (by
      rw [Real.norm_eq_abs]
      simpa only [hu,Function.comp_apply] using hb ω) le_rfl)
  have hn := (hp H hi).2
  have hq (ω : Field 2) :
      conj (H (read v ω)) * H (read u ω) =
        ((X ω - a) * (Y ω - ∫ η, Y η ∂μ.toMeasure) : ℝ) := by
    rw [← he]
    change _ = (((X ω - a)*(Y ω - a) : ℝ) : ℂ)
    simp only [H,hu,hv,Function.comp_apply,Complex.conj_ofReal,Complex.ofReal_mul,mul_comm]
  simp_rw [hq] at hn
  rw [integral_complex_ofReal,Complex.ofReal_re] at hn
  change 0 ≤ covariance X Y μ.toMeasure at hn
  rw [covariance_eq_sub hx hy,← he,← sq] at hn
  exact sub_nonneg.mp hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
