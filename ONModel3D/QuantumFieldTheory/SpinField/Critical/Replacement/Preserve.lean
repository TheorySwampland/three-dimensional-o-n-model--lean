module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement.Comparison

/-! Integrate the surface comparison over the common environment.
At zero spontaneous magnetization the positive-boundary replacement
has zero mean height on every finite set, almost surely in the environment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Sign
open scoped Topology InnerProductSpace NNReal

variable {N : ℕ+} {β : ℝ} {μ ν : ProbabilityMeasure (SpinConfiguration N)}
  {Λ Ω S : Finset Site} {u : Spin N} {σ τ : SpinConfiguration N}

theorem measurable_reading (u : Spin N) (hβ : 0 ≤ β) {F : SpinConfiguration N → ℝ}
    (hc : Continuous F) : Measurable (fun σ => ∫ τ, F τ ∂(limitLaw u β σ).toMeasure) :=
  measurable_of_tendsto_metrizable (f := fun n σ => plus u β (box n) F σ)
    (fun _ => (continuous_plus u β _ hc).measurable)
    (tendsto_pi_nhds.mpr fun σ => (tendsto_plus u hβ σ hc).comp tendsto_box)

theorem integrable_reading (u : Spin N) (hβ : 0 ≤ β) (μ : ProbabilityMeasure (SpinConfiguration N))
    {F : SpinConfiguration N → ℝ} (hc : Continuous F) :
    Integrable (fun σ => ∫ τ, F τ ∂(limitLaw u β σ).toMeasure) μ.toMeasure := by
  let G : C(SpinConfiguration N,ℝ) := ⟨F,hc⟩
  exact (integrable_const ‖G‖).mono' (measurable_reading u hβ hc).aestronglyMeasurable
    (Eventually.of_forall fun σ => integral_bound (limitLaw u β σ) G)

theorem surface (u : Spin N) (hβ : 0 ≤ β) (hg : IsGibbsState β μ) :
    SurfaceBound (replacement u hβ μ) μ := by
  refine ⟨248 * |β|,fun r F hc hp hd => ?_⟩
  rw [integral_replacement u hβ μ hc,← integral_update hg u (box (r+1)) hc,← integral_const_mul]
  exact integral_mono (integrable_reading u hβ μ hc)
    (((continuous_update u β _ hc).integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul _)
    (fun σ => limit_le_surface u hβ σ r hc hp hd)

theorem gibbs (u : Spin N) (hβ : 0 ≤ β) (ht : IsTranslationInvariant μ) (hg : IsGibbsState β μ) :
    IsGibbsState β (replacement u hβ μ) :=
  (surface u hβ hg).gibbs (stationary u hβ ht) hg

theorem mean_zero (u : Spin N) (hβ : 0 ≤ β) (hm : spontaneousMagnetization N β = 0)
    (ht : IsTranslationInvariant μ) (hg : IsGibbsState β μ) :
    magnetization (replacement u hβ μ) = 0 := by
  by_contra hn
  exact hm.symm.not_lt ((spontaneousMagnetization_pos_iff N β).mpr
    ⟨_,stationary u hβ ht,gibbs u hβ ht hg,hn⟩)

theorem ae_height_zero (u : Spin N) (hβ : 0 ≤ β) (hm : spontaneousMagnetization N β = 0)
    (ht : IsTranslationInvariant μ) (hg : IsGibbsState β μ) (S : Finset Site) :
    ∀ᵐ σ ∂μ.toMeasure, (∫ τ, observe (heightSum u S) τ ∂(limitLaw u β σ).toMeasure) = 0 := by
  let F := observe (heightSum u S)
  have hm' : readings (replacement u hβ μ) F = 0 := by
    rw [readings_heightSum]
    simp only [(translationInvariant_iff _).mp (stationary u hβ ht),mean_zero u hβ hm ht hg,
      inner_zero_right,Finset.sum_const_zero]
  rw [readings,integral_replacement u hβ μ F.continuous] at hm'
  have hp (σ) : 0 ≤ ∫ τ, F τ ∂(limitLaw u β σ).toMeasure :=
    ge_of_tendsto (tendsto_plus u hβ σ F.continuous)
      (Eventually.of_forall fun Λ => plus_height_nonneg u hβ Λ S σ)
  exact (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hp)
    (integrable_reading u hβ μ F.continuous)).mp hm'

theorem tendsto_height (u : Spin N) (hβ : 0 ≤ β) (hm : spontaneousMagnetization N β = 0)
    (ht : IsTranslationInvariant μ) (hg : IsGibbsState β μ) (hν : ν.toMeasure ≪ μ.toMeasure)
    (S : Finset Site) :
    ∀ᵐ σ ∂ν.toMeasure, Tendsto (fun Λ => plus u β Λ (observe (heightSum u S)) σ) atTop (𝓝 0) := by
  filter_upwards [(ae_height_zero u hβ hm ht hg S).filter_mono
    (Measure.ae_le_iff_absolutelyContinuous.mpr hν)] with σ hσ
  exact hσ ▸ tendsto_plus u hβ σ (observe (heightSum u S)).continuous

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement
end
