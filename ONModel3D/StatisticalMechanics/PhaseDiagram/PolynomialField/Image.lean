module

public import ONModel3D.Definition
public import MaximalCorrelation.Definition
import MaximalCorrelation.Covariance

/-! Single-site images for the joint long-wave limit in embedding/polynomial.md.
Spatial transformations commute with a pointwise map, and every local L²
observable on the image pulls back to the same finite set of sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField

open MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 ReflectionPositive
  IsReflectionPositiveState covariance_comp)

variable {N M : ℕ+} {Q : Spin N → Spin M} {ν : ProbabilityMeasure (SpinConfiguration N)}

def imageConfig (Q : Spin N → Spin M) (σ : SpinConfiguration N) : SpinConfiguration M :=
  fun x => Q (σ x)

def imageLaw (Q : Spin N → Spin M) (ν : ProbabilityMeasure (SpinConfiguration N)) :
    ProbabilityMeasure (SpinConfiguration M) :=
  ν.map (imageConfig Q)

theorem continuous_imageConfig (hQ : Continuous Q) : Continuous (imageConfig Q) :=
  continuous_pi fun x => hQ.comp (continuous_apply x)

theorem measurePreserving_imageConfig (Q : Spin N → Spin M)
    (ν : ProbabilityMeasure (SpinConfiguration N)) (hQ : Continuous Q) :
    MeasurePreserving (imageConfig Q) ν.toMeasure (imageLaw Q ν).toMeasure :=
  ⟨(continuous_imageConfig hQ).measurable,rfl⟩

theorem integral_imageLaw (Q : Spin N → Spin M) (ν : ProbabilityMeasure (SpinConfiguration N))
    (hQ : Continuous Q) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : SpinConfiguration M → E} (hF : Continuous F) :
    (∫ σ, F σ ∂(imageLaw Q ν).toMeasure) = ∫ σ, F (imageConfig Q σ) ∂ν.toMeasure :=
  integral_map (continuous_imageConfig hQ).measurable.aemeasurable hF.aestronglyMeasurable

private theorem measurable_reindex (θ : Site → Site) :
    Measurable (fun σ : SpinConfiguration M => σ ∘ θ) :=
  Measurable.of_eval fun x => measurable_pi_apply (θ x)

private theorem preserving_reindex (hQ : Continuous Q) (θ : Site → Site)
    (hθ : MeasurePreserving (fun σ => σ ∘ θ) ν.toMeasure ν.toMeasure) :
    MeasurePreserving (fun σ => σ ∘ θ) (imageLaw Q ν).toMeasure (imageLaw Q ν).toMeasure :=
  (measurePreserving_imageConfig Q ν hQ).of_semiconj hθ (fun _ => rfl) (measurable_reindex θ)

theorem stationary_imageLaw (hQ : Continuous Q) (ht : IsTranslationInvariant ν) :
    IsTranslationInvariant (imageLaw Q ν) :=
  fun a => preserving_reindex hQ (fun x => a + x) (ht a)

private theorem local_imageConfig (hQ : Continuous Q) {A : Set Site}
    {F : SpinConfiguration M → ℝ} (hF : IsLocalL2 (imageLaw Q ν).toMeasure A F) :
    IsLocalL2 ν.toMeasure A (F ∘ imageConfig Q) :=
  ⟨hF.measurable.comp (continuous_imageConfig hQ).measurable,
    hF.memLp.comp_measurePreserving (measurePreserving_imageConfig Q ν hQ),
    fun _ _ h => hF.dependsOn fun x hx => congrArg Q (h x hx)⟩

private theorem positive_imageLaw (hQ : Continuous Q) {S : Set Site} {θ : Site → Site}
    (hr : ReflectionPositive ν.toMeasure S θ) :
    ReflectionPositive (imageLaw Q ν).toMeasure S θ := by
  intro A hA hS F hF
  have hi : Measurable (fun σ => F σ * F (σ ∘ θ)) :=
    hF.measurable.mul (hF.measurable.comp (measurable_reindex θ))
  rw [imageLaw, ProbabilityMeasure.toMeasure_map, integral_map
    (continuous_imageConfig hQ).measurable.aemeasurable hi.aestronglyMeasurable]
  exact hr A hA hS _ (local_imageConfig hQ hF)

theorem reflectionPositive_imageLaw (hQ : Continuous Q)
    (hr : IsReflectionPositiveState ν.toMeasure) :
    IsReflectionPositiveState (imageLaw Q ν).toMeasure := by
  have hs := stationary_imageLaw hQ hr.stationary
  refine ⟨hs, ?_, fun π ε hε => preserving_reindex hQ _ (hr.cubic π ε hε),
    fun i k => positive_imageLaw hQ (hr.axis i k),
    fun i j hij ε hε k => positive_imageLaw hQ (hr.diagonal i j hij ε hε k)⟩
  intro A B hA hB F H hF hH
  refine (hr.mixing A B hA hB _ _ (local_imageConfig hQ hF)
    (local_imageConfig hQ hH)).congr fun a => ?_
  exact covariance_comp (measurePreserving_imageConfig Q ν hQ) hF.memLp
    (hH.memLp.comp_measurePreserving (hs a))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField
end
