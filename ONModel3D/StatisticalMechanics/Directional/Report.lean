module

public import ONModel3D.StatisticalMechanics.Directional.Observe
public import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! The law of the complete record and its finite marginals,
ising-ii/random.md, lines 11, 32 and 112–114. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional.Channel

open MeasureTheory ProbabilityTheory

variable {N : ℕ+} {β : ℝ} (M : Channel N β)

def reports (μ : ProbabilityMeasure (SpinConfiguration N)) : ProbabilityMeasure M.Record :=
  ⟨M.observeKernel ∘ₘ μ.toMeasure, inferInstance⟩

theorem reports_word (B : Finset Site) (μ : ProbabilityMeasure (SpinConfiguration N))
    (u : M.Word B) :
    ((M.reports μ).toMeasure.map (M.word B)).real {u} = M.law B μ u := by
  rw [measureReal_def, Measure.map_apply (M.word_measurable B) (M.word_singleton B u)]
  change ((M.observeKernel ∘ₘ μ.toMeasure) (M.word B ⁻¹' {u})).toReal = _
  rw [Measure.bind_apply ((M.word_measurable B) (M.word_singleton B u))
    M.observeKernel.aemeasurable]
  change (∫⁻ σ, M.observeKernel σ {z | M.word B z = u} ∂μ.toMeasure).toReal = _
  simp only [M.observe_word]
  have hi : Integrable (M.likelihood B (M.extend B u)) μ.toMeasure :=
    (M.likelihood_continuous _ _).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun σ => (M.likelihood_pos _ _ σ).le)]
  exact ENNReal.toReal_ofReal (M.law_pos B μ u).le

theorem integral_word (B : Finset Site) (μ : ProbabilityMeasure (SpinConfiguration N))
    (f : M.Word B → ℝ) :
    (∫ z, f (M.word B z) ∂(M.reports μ).toMeasure) = ∑ u, M.law B μ u * f u := by
  let : MeasurableSingletonClass (M.Word B) := ⟨M.word_singleton B⟩
  rw [← integral_map (M.word_measurable B).aemeasurable
    (measurable_of_finite f).aestronglyMeasurable, integral_fintype Integrable.of_finite]
  simp only [M.reports_word, smul_eq_mul]

end QFTModel.ONModel3D.StatisticalMechanics.Directional.Channel
end
