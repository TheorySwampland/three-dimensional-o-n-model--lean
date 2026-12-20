module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.PlanarDiagram
public import MaximalCorrelation.Covariance

/-! Internal rotations commute with every spatial reindexing. Pulling back
an observable preserves its finite support and transports both reflected
pairings and the mixing condition. The planar orbit theorem then applies
also when the magnetization vanishes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open QFTInfra.LatticeMaximalCorrelation
  (IsLocalL2 ReflectionPositive IsReflectionPositiveState covariance_comp)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem rotateConfig_measurePreserving (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N)
    (ν : ProbabilityMeasure (SpinConfiguration N)) :
    MeasurePreserving (rotateConfig U) ν.toMeasure (rotateLaw U ν).toMeasure :=
  ⟨(rotateConfig U).measurable, by rw [rotateLaw, ProbabilityMeasure.toMeasure_map]⟩

theorem isLocalL2_rotateConfig (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) {A : Set Site}
    {F : SpinConfiguration N → ℝ} (hF : IsLocalL2 (rotateLaw U ν).toMeasure A F) :
    IsLocalL2 ν.toMeasure A (F ∘ rotateConfig U) := by
  refine ⟨hF.measurable.comp (rotateConfig U).measurable,
    hF.memLp.comp_measurePreserving (rotateConfig_measurePreserving U ν), ?_⟩
  intro σ τ h
  apply hF.dependsOn
  intro x hx
  exact congrArg (rotateSpin U) (h x hx)

theorem reflectionPositive_rotateConfig (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N)
    {half : Set Site} {θ : Site → Site} (h : ReflectionPositive ν.toMeasure half θ) :
    ReflectionPositive (rotateLaw U ν).toMeasure half θ := by
  intro A hA ha F hF
  rw [← (rotateConfig_measurePreserving U ν).integral_comp
    (rotateConfig U).measurableEmbedding (fun σ => F σ * F (σ ∘ θ))]
  exact h A hA ha _ (isLocalL2_rotateConfig U hF)

theorem reflectionPositive_rotateLaw (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N)
    (h : IsReflectionPositiveState ν.toMeasure) :
    IsReflectionPositiveState (rotateLaw U ν).toMeasure := by
  have hr := rotateConfig_measurePreserving U ν
  have ht : IsTranslationInvariant (rotateLaw U ν) := stationary_rotate U h.stationary
  refine ⟨ht, ?_, ?_, fun i k => reflectionPositive_rotateConfig U (h.axis i k),
    fun i j hij ε hε k => reflectionPositive_rotateConfig U (h.diagonal i j hij ε hε k)⟩
  · intro A B hA hB F H hF hH
    refine (h.mixing A B hA hB _ _ (isLocalL2_rotateConfig U hF)
      (isLocalL2_rotateConfig U hH)).congr' (Eventually.of_forall fun a => ?_)
    exact covariance_comp hr hF.memLp (hH.memLp.comp_measurePreserving (ht a))
  · intro π ε hε
    have hc := h.cubic π ε hε
    exact hr.of_semiconj hc (fun _ => rfl) hc.measurable

theorem reflectionPositive_two_of_plus (hβ : 0 < β)
    (hp : IsReflectionPositiveState (XY.plusState β).toMeasure)
    {ν : ProbabilityMeasure (SpinConfiguration 2)} (he : IsErgodicGibbsState β ν) :
    IsReflectionPositiveState ν.toMeasure := by
  obtain ⟨U,rfl⟩ := (uniqueIsotropic_two hβ).orbit he (XY.plus_ergodic hβ.le)
  exact reflectionPositive_rotateLaw U hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
