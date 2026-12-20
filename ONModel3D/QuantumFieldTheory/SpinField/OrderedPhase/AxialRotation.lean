module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.WallRotation
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.WardLimit
public import ONModel3D.StatisticalMechanics.PhaseDiagram.OrbitClassification

/-! Rotating the spin configuration, centering vector and test direction
together leaves every reading unchanged. Thus a symmetry of the spin law
preserves directional variances of any field limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory
open scoped InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open Critical (RealTest)

variable {N : ℕ+} {β m : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {R : ℕ → Scale} {μ : FieldLaw N}

theorem fluctuation_direction_rotate (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N)
    (v : SpinSpace N) (r : Scale) (b : SpinSpace N) (f : RealTest)
    (σ : SpinConfiguration N) :
    fluctuation (U v) r (rotateConfig U σ) (directionTest (U b) f) =
      fluctuation v r σ (directionTest b f) := by
  refine ((isFluctuation (U v) r).2 (rotateConfig U σ) (directionTest (U b) f)).unique
    (((isFluctuation v r).2 σ (directionTest b f)).congr_fun ?_)
  intro x
  change r.val ^ (-(5 : ℝ) / 2) * ⟪f (samplePoint r x) • U b, U (σ x).val - U v⟫_ℝ =
    r.val ^ (-(5 : ℝ) / 2) * ⟪f (samplePoint r x) • b, (σ x).val - v⟫_ℝ
  rw [← U.map_smul, ← map_sub, U.inner_map_map]

theorem integral_direction_rotate_at_scale (ν : ProbabilityMeasure (SpinConfiguration N))
    (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) (r : Scale) (b : SpinSpace N) (f : RealTest) :
    (∫ σ, (fluctuation (magnetization (rotateLaw U ν)) r σ (directionTest (U b) f))^2
      ∂(rotateLaw U ν).toMeasure) =
    ∫ σ, (fluctuation (magnetization ν) r σ (directionTest b f))^2 ∂ν.toMeasure := by
  rw [magnetization_rotate, ← (rotateConfig_measurePreserving U ν).integral_comp
    (rotateConfig U).measurableEmbedding]
  simp only [fluctuation_direction_rotate]

theorem integral_direction_rotate
    (hl : HasFieldLimit atTop (fun n => ν.map (fluctuation (magnetization ν) (R n))) μ)
    (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) (hu : rotateLaw U ν = ν)
    (b : SpinSpace N) (f : RealTest) :
    (∫ ω, (ω (directionTest (U b) f))^2 ∂μ.toMeasure) =
      ∫ ω, (ω (directionTest b f))^2 ∂μ.toMeasure := by
  refine tendsto_nhds_unique_of_eventuallyEq (tendsto_fluctuation_sq hl (directionTest (U b) f))
    (tendsto_fluctuation_sq hl (directionTest b f)) ?_
  filter_upwards with n
  simpa only [hu] using integral_direction_rotate_at_scale ν U (R n) b f

theorem rotateLaw_of_classification_fix {e : Spin N}
    (hc : ∃ phase : MagnetizationSphere N β → ProbabilityMeasure (SpinConfiguration N),
      ClassifiesPhases β phase)
    (he : IsErgodicGibbsState β ν) (hmag : magnetization ν = m • e.val)
    (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) (hU : U e.val = e.val) :
    rotateLaw U ν = ν := by
  apply ((classification_iff_reference he).mp hc).2.1 U
  rw [hmag, U.map_smul, hU]

theorem rotateLaw_two_of_fix {ν : ProbabilityMeasure (SpinConfiguration 2)} {e : Spin 2}
    (hβ : 0 < β) (he : IsErgodicGibbsState β ν) (hmag : magnetization ν = m • e.val)
    (U : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2) (hU : U e.val = e.val) :
    rotateLaw U ν = ν :=
  rotateLaw_of_classification_fix (phase_diagram_two.2.2 β hβ).2.2 he hmag U hU

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
