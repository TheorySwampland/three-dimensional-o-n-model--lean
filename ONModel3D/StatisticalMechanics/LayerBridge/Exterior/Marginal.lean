module

public import ONModel3D.StatisticalMechanics.LayerBridge.Exterior.Joint
public import ONModel3D.StatisticalMechanics.LayerBridge.Exterior.Relative

/-! The density ratio between the two window laws and the corresponding
relative entropy, os/vector/surface.md, lines 98–105, equation (7). -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Exterior

open MeasureTheory
variable {N : ℕ+} {β : ℝ} {B : Finset Site}
    {μ ν : ProbabilityMeasure (SpinConfiguration N)}

theorem integral_ratio (hμ : ResamplesWindow β B μ) (Ω : Finset Site)
    (σ : SpinConfiguration N) (hu : ResamplesWindow β B (updateLaw β Ω σ))
    (F : C(Pattern N B,ℝ)) :
    (∫ η, F η * ratio β Ω B μ (σ,η) ∂μ.toMeasure.map (read B)) =
      ∫ τ, F (read B τ) ∂(updateLaw β Ω σ).toMeasure := by
  have hc : Continuous (fun η => F η * ratio β Ω B μ (σ,η)) :=
    F.continuous.mul (continuous_curry σ (continuous_ratio β Ω B μ))
  refine (integral_map (continuous_read B).measurable.aemeasurable hc.aestronglyMeasurable).trans
    ((integral_window hμ hc.measurable).trans (Eq.trans ?_
      (integral_window hu F.continuous.measurable).symm))
  apply integral_congr_ae
  filter_upwards with η
  rw [ratio, mul_assoc, div_mul_cancel₀ _ (windowDensity_pos β μ η).ne']

theorem marginal_klDiv (hμ : ResamplesWindow β B μ) (hν : ResamplesWindow β B ν) :
    InformationTheory.klDiv (μ.toMeasure.map (read B)) (ν.toMeasure.map (read B)) =
      ENNReal.ofReal (Lateral.entropy β B μ ν) := by
  let D (η : Pattern N B) := windowDensity N B (β,μ) η / windowDensity N B (β,ν) η
  have hp (η) : 0 < D η := div_pos (windowDensity_pos _ _ _) (windowDensity_pos _ _ _)
  have hc : Continuous D := (windowDensity N B (β,μ)).continuous.div
    (windowDensity N B (β,ν)).continuous (fun x => (windowDensity_pos β ν x).ne')
  have hmap (ρ : ProbabilityMeasure (SpinConfiguration N)) (hρ : ResamplesWindow β B ρ) :
      ρ.toMeasure.map (read B) = (reference N B).withDensity
        (fun η => ENNReal.ofReal (windowDensity N B (β,ρ) η)) :=
    marginal_eq_withDensity hρ
  have he : μ.toMeasure.map (read B) =
      (ν.toMeasure.map (read B)).withDensity (fun x => ENNReal.ofReal (D x)) := by
    rw [hmap μ hμ, hmap ν hν, ← withDensity_mul _
      (windowDensity N B (β,ν)).continuous.measurable.ennreal_ofReal hc.measurable.ennreal_ofReal]
    congr 1
    funext η
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (windowDensity_pos β ν η).le, mul_comm]
    exact congrArg ENNReal.ofReal (div_mul_cancel₀ _ (windowDensity_pos β ν η).ne').symm
  rw [klDiv_eq_log hc hp he, integral_map (continuous_read B).measurable.aemeasurable
    (hc.log (fun η => (hp η).ne')).aestronglyMeasurable]
  simp only [D, Real.log_div (windowDensity_pos β μ _).ne' (windowDensity_pos β ν _).ne']
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Exterior
