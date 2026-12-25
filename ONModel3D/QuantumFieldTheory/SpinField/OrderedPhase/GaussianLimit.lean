module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Identification
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.GoldstoneCriterion
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.FieldUnique

/-! The full centered Gaussian limit before excluding a longitudinal
coefficient. Reflection is used to identify each cluster law. The
coefficient is fixed by the lattice state and is common to all scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open ProbabilityTheory
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)

variable {N : ℕ+} {β m α ℓ : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {μ ρ : FieldLaw N} {A : LinearMap.BilinForm ℝ (SpinSpace N)} {e : Spin N}

structure IsNewtonField (A : LinearMap.BilinForm ℝ (SpinSpace N)) (μ : FieldLaw N) : Prop where
  gaussian : ∀ f : SpinTest N, IsGaussian (μ.toMeasure.map (fun ω => ω f))
  centered : ∀ f : SpinTest N, (∫ ω, ω f ∂μ.toMeasure) = 0
  pair : ∀ f g : SpinTest N, (∫ ω, ω f * ω g ∂μ.toMeasure) = vectorPair A f g

theorem IsNewtonField.map_eval (h : IsNewtonField A μ) (f : SpinTest N) :
    μ.toMeasure.map (fun ω => ω f) = gaussianReal 0 (vectorPair A f f).toNNReal := by
  have hx : Measurable (fun ω : Field N => ω f) := (continuous_eval_const f).measurable
  rw [IsGaussian.eq_gaussianReal _ (h.gaussian f),
    integral_map hx.aemeasurable measurable_id.aestronglyMeasurable,
    variance_map measurable_id.aemeasurable hx.aemeasurable,Function.id_comp,
    variance_eq_integral hx.aemeasurable]
  simp only [id_eq,h.centered,sub_zero,sq,h.pair]

theorem IsNewtonField.unique (hμ : IsNewtonField A μ) (hρ : IsNewtonField A ρ) : μ = ρ :=
  fieldLaw_ext_of_map_eval fun f => (hμ.map_eval f).trans (hρ.map_eval f).symm

theorem gaussianClusters_of_infrared (he : InfraredControl β ν) (hβ : 0 < β)
    (hr : IsReflectionPositiveState ν.toMeasure) : GaussianClusters ν := by
  intro R μ hR hl
  have h : Wick.Realized μ := Wick.realized_of_limit he hβ hr hR hl
  exact h.isGaussian

theorem CommonAmplitude.newtonField_of_infrared (h : CommonAmplitude ν A)
    (he : InfraredControl β ν) (hβ : 0 < β) (hr : IsReflectionPositiveState ν.toMeasure)
    {R : ℕ → Scale} (hR : Tendsto R atTop atTop)
    (hl : HasFieldLimit atTop (fun n => ν.map (fluctuation (magnetization ν) (R n))) μ) :
    IsNewtonField A μ :=
  ⟨gaussianClusters_of_infrared he hβ hr hR hl,integral_subseq_zero he.stationary rfl hl,h.vector hR hl⟩

theorem CommonAmplitude.full_limit_of_infrared (h : CommonAmplitude ν A)
    (he : InfraredControl β ν) (hβ : 0 < β) (hr : IsReflectionPositiveState ν.toMeasure) :
    ∃ μ : FieldLaw N, IsNewtonField A μ ∧
      HasFieldLimit atTop (fun r => ν.map (fluctuation (magnetization ν) r)) μ := by
  obtain ⟨R,μ,hR,hl⟩ := exists_centered_limit_of_infrared he hβ
  have hμ := h.newtonField_of_infrared he hβ hr hR hl
  refine ⟨μ,hμ,(fluctuation_limit_iff_unique_of_infrared he hβ rfl).mpr ?_⟩
  intro S hS ρ hρ
  exact (h.newtonField_of_infrared he hβ hr hS hρ).unique hμ

theorem exists_gaussian_limit_of_infrared (he : InfraredControl β ν) (hβ : 0 < β)
    (hr : IsReflectionPositiveState ν.toMeasure) :
    ∃ (A : LinearMap.BilinForm ℝ (SpinSpace N)) (μ : FieldLaw N),
      CommonAmplitude ν A ∧ IsNewtonField A μ ∧
      HasFieldLimit atTop (fun r => ν.map (fluctuation (magnetization ν) r)) μ := by
  obtain ⟨A,h⟩ := exists_commonAmplitude_of_infrared he hβ hr
  obtain ⟨μ,hμ,hl⟩ := h.full_limit_of_infrared he hβ hr
  exact ⟨A,μ,h,hμ,hl⟩

theorem gaussianClusters (he : IsErgodicGibbsState β ν) (hβ : 0 < β)
    (hr : IsReflectionPositiveState ν.toMeasure) : GaussianClusters ν :=
  gaussianClusters_of_infrared (InfraredControl.of_ergodic he hβ) hβ hr

theorem CommonAmplitude.newtonField (h : CommonAmplitude ν A)
    (he : IsErgodicGibbsState β ν) (hβ : 0 < β) (hr : IsReflectionPositiveState ν.toMeasure)
    {R : ℕ → Scale} (hR : Tendsto R atTop atTop)
    (hl : HasFieldLimit atTop (fun n => ν.map (fluctuation (magnetization ν) (R n))) μ) :
    IsNewtonField A μ :=
  h.newtonField_of_infrared (InfraredControl.of_ergodic he hβ) hβ hr hR hl

theorem CommonAmplitude.full_limit (h : CommonAmplitude ν A)
    (he : IsErgodicGibbsState β ν) (hβ : 0 < β) (hr : IsReflectionPositiveState ν.toMeasure) :
    ∃ μ : FieldLaw N, IsNewtonField A μ ∧
      HasFieldLimit atTop (fun r => ν.map (fluctuation (magnetization ν) r)) μ :=
  h.full_limit_of_infrared (InfraredControl.of_ergodic he hβ) hβ hr

theorem exists_gaussian_limit (he : IsErgodicGibbsState β ν) (hβ : 0 < β)
    (hr : IsReflectionPositiveState ν.toMeasure) :
    ∃ (A : LinearMap.BilinForm ℝ (SpinSpace N)) (μ : FieldLaw N),
      CommonAmplitude ν A ∧ IsNewtonField A μ ∧
      HasFieldLimit atTop (fun r => ν.map (fluctuation (magnetization ν) r)) μ :=
  exists_gaussian_limit_of_infrared (InfraredControl.of_ergodic he hβ) hβ hr

theorem exists_gaussian_limit_two {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (he : IsErgodicGibbsState β ν) (hβ : 0 < β) :
    ∃ (A : LinearMap.BilinForm ℝ (SpinSpace 2)) (μ : FieldLaw 2),
      CommonAmplitude ν A ∧ IsNewtonField A μ ∧
      HasFieldLimit atTop (fun r => ν.map (fluctuation (magnetization ν) r)) μ :=
  exists_gaussian_limit he hβ (reflectionPositive_two hβ he)

theorem AxialAmplitude.goldstone_iff_longitudinal (h : AxialAmplitude ν e α ℓ)
    (he : IsErgodicGibbsState β ν) (hβ : 0 < β) (hr : IsReflectionPositiveState ν.toMeasure)
    (hm : 0 < m) (hmag : magnetization ν = m • e.val) :
    (∃ (a : ℝ) (μ : FieldLaw N) (F : Scale → SpinConfiguration N → Field N),
      0 < a ∧ m^2 ≤ β*a ∧ β*a ≤ 1 ∧
      (∀ r, IsFluctuation (m • e.val) r (F r)) ∧
      HasFieldLimit atTop (fun r => ν.map (F r)) μ ∧ IsTransverseFreeField e a μ) ↔
      LongitudinalZero ν e :=
  (h.goldstone_iff he hβ hm hmag).trans (and_iff_right (gaussianClusters he hβ hr))

theorem goldstone_two_iff_longitudinal {ν : ProbabilityMeasure (SpinConfiguration 2)} {e : Spin 2}
    (he : IsErgodicGibbsState β ν) (hβ : 0 < β) (hm : 0 < m)
    (hmag : magnetization ν = m • e.val) :
    (∃ (a : ℝ) (μ : FieldLaw 2) (F : Scale → SpinConfiguration 2 → Field 2),
      0 < a ∧ m^2 ≤ β*a ∧ β*a ≤ 1 ∧
      (∀ r, IsFluctuation (m • e.val) r (F r)) ∧
      HasFieldLimit atTop (fun r => ν.map (F r)) μ ∧ IsTransverseFreeField e a μ) ↔
      LongitudinalZero ν e :=
  (goldstone_two_iff he hβ hm hmag).trans
    (and_iff_right (gaussianClusters he hβ (reflectionPositive_two hβ he)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
