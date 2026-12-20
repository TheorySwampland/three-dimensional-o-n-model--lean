module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Orbit
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Group.Integral

/-! Uniqueness among Gibbs laws invariant under translations and internal
orthogonal transformations is equivalent to a single ergodic orbit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N : ℕ+} {β : ℝ} {μ ν : ProbabilityMeasure (SpinConfiguration N)}

instance uniformGroup_right (N : ℕ+) : (uniformGroup N).toMeasure.IsMulRightInvariant := by
  constructor
  intro g
  have : IsProbabilityMeasure ((uniformGroup N).toMeasure.map (· * g)) :=
    ⟨by rw [Measure.map_apply (continuous_mul_const g).measurable MeasurableSet.univ,
      Set.preimage_univ,measure_univ]⟩
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure
    ((uniformGroup N).toMeasure.map (· * g)) (uniformGroup N).toMeasure

def IsIsotropic (μ : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N, rotateLaw U μ = μ

def UniqueIsotropic (N : ℕ+) (β : ℝ) : Prop :=
  {μ : ProbabilityMeasure (SpinConfiguration N) |
    IsTranslationInvariant μ ∧ IsGibbsState β μ ∧ IsIsotropic μ}.Subsingleton

def StabilizerInvariant (μ : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N,
    U (magnetization μ) = magnetization μ → rotateLaw U μ = μ

theorem stationary_orthogonalAverage (ht : IsTranslationInvariant μ) :
    IsTranslationInvariant (orthogonalAverage μ) :=
  translationInvariant_mixture _ _ fun g => stationary_rotate (spinAction g) ht

theorem isotropic_orthogonalAverage (μ : ProbabilityMeasure (SpinConfiguration N)) :
    IsIsotropic (orthogonalAverage μ) := by
  intro U
  let h : SpinGroup N := (Unitary.linearIsometryEquiv.symm U)⁻¹
  have he (g : SpinGroup N) :
      rotateLaw U (rotateLaw (spinAction g) μ) = rotateLaw (spinAction (g*h)) μ := by
    rw [rotateLaw_trans,spinAction,spinAction,mul_inv_rev,map_mul,
      show Unitary.linearIsometryEquiv h⁻¹ = U by simp [h]]
    rfl
  apply ext_of_observe
  intro S F
  have ht := integral_mul_right_eq_self (μ := (uniformGroup N).toMeasure)
    (fun g => readings (rotateLaw (spinAction g) μ) (observe F)) h
  simp only [← he,readings] at ht
  rw [rotateLaw,ProbabilityMeasure.toMeasure_map,
    integral_map (rotateConfig U).measurable.aemeasurable (observe F).continuous.aestronglyMeasurable,
    orthogonalAverage,integral_mixture (F := fun x => observe F (rotateConfig U x))
      _ _ ((observe F).continuous.comp (rotateConfig U).continuous),
    integral_mixture _ _ (observe F).continuous]
  simp only [rotateLaw,ProbabilityMeasure.toMeasure_map,integral_map
    (rotateConfig U).measurable.aemeasurable (observe F).continuous.aestronglyMeasurable] at ht
  exact ht

theorem UniqueIsotropic.average (hu : UniqueIsotropic N β)
    (ht : IsTranslationInvariant μ) (hg : IsGibbsState β μ)
    (hs : IsTranslationInvariant ν) (hf : IsGibbsState β ν) :
    orthogonalAverage μ = orthogonalAverage ν :=
  hu ⟨stationary_orthogonalAverage ht,gibbs_orthogonalAverage hg,isotropic_orthogonalAverage μ⟩
     ⟨stationary_orthogonalAverage hs,gibbs_orthogonalAverage hf,isotropic_orthogonalAverage ν⟩

theorem UniqueIsotropic.orbit (hu : UniqueIsotropic N β)
    (hμ : IsErgodicGibbsState β μ) (hν : IsErgodicGibbsState β ν) :
    ∃ U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N, rotateLaw U ν = μ :=
  orbit_of_average hμ hν (hu.average hμ.2.1 hμ.1 hν.2.1 hν.1)

theorem UniqueIsotropic.length (hu : UniqueIsotropic N β) (hμ : IsErgodicGibbsState β μ) :
    ‖magnetization μ‖ = spontaneousMagnetization N β := by
  obtain ⟨ν,hν,hm⟩ := exists_ergodic_maximizer N β
  obtain ⟨U,rfl⟩ := hu.orbit hμ hν
  rw [magnetization_rotate,U.norm_map,hm]

theorem readings_eq_of_ergodic (ht : IsTranslationInvariant μ) (hg : IsGibbsState β μ)
    (F : C(SpinConfiguration N,ℝ)) {c : ℝ}
    (hc : ∀ ν : ProbabilityMeasure (SpinConfiguration N), IsErgodicGibbsState β ν →
      readings ν F = c) : readings μ F = c := by
  obtain ⟨ν,hν,hmax⟩ := exists_ergodic_max β F
  refine (hmax μ ht hg).trans_eq (hc ν hν) |>.antisymm ?_
  obtain ⟨ρ,hρ,hmin⟩ := exists_ergodic_max β (-F)
  have h := hmin μ ht hg
  have hn (τ : ProbabilityMeasure (SpinConfiguration N)) : readings τ (-F) = -readings τ F :=
    integral_neg F
  rw [hn,hn,hc ρ hρ,neg_le_neg_iff] at h
  exact h

theorem average_of_ergodic (ht : IsTranslationInvariant μ) (hg : IsGibbsState β μ)
    (hc : ∀ ρ : ProbabilityMeasure (SpinConfiguration N), IsErgodicGibbsState β ρ →
      orthogonalAverage ρ = ν) : orthogonalAverage μ = ν := by
  apply ext_of_observe
  intro S F
  rw [← integral_averageTest]
  apply readings_eq_of_ergodic ht hg
  intro ρ hρ
  rw [readings,integral_averageTest,hc ρ hρ]

theorem uniqueIsotropic_iff_orbit (hν : IsErgodicGibbsState β ν) :
    UniqueIsotropic N β ↔
    ∀ μ : ProbabilityMeasure (SpinConfiguration N), IsErgodicGibbsState β μ →
      ∃ U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N, rotateLaw U ν = μ := by
  refine ⟨fun h _ hμ => h.orbit hμ hν,fun h => ?_⟩
  have hc (ρ : ProbabilityMeasure (SpinConfiguration N)) (hr : IsErgodicGibbsState β ρ) :
      orthogonalAverage ρ = orthogonalAverage ν :=
    (average_eq_iff_orbit hr hν).mpr (h ρ hr)
  rintro μ ⟨ht,hg,hi⟩ ρ ⟨hs,hf,hj⟩
  exact (orthogonalAverage_eq_self hi).symm.trans ((average_of_ergodic ht hg hc).trans
    ((average_of_ergodic hs hf hc).symm.trans (orthogonalAverage_eq_self hj)))


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
