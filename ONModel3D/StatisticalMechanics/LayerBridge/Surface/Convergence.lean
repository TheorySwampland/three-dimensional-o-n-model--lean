module

public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Cluster

/-! Identification of both coordinates of a joint cluster law by purity
of their barycenters, os/vector/surface.md, lines 42–52. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface

open Filter
open scoped Topology

open MeasureTheory PhaseDiagram LayerChain

variable {N : ℕ+} {β : ℝ} {k : Fin 3}
    {u v : ℕ → State N β} {π : ProbabilityMeasure (State N β × State N β)}
    {ρ : State N β}

theorem empirical_dirac (hp : IsPureGibbsState β ρ.val)
    (hu : ∀ ν, IsGibbsState β ν →
      (∀ j : Fin 3, j ≠ k → translate (Pi.single j 1) ν = ν) → ν = ρ.val)
    (hc : MapClusterPt π atTop (fun L => empirical k L (u L) (v L))) :
    π.toMeasure = Measure.dirac (ρ,ρ) := by
  have h {P : State N β × State N β → ProbabilityMeasure (SpinConfiguration N)}
      (hf : Continuous P) (hg : ∀ z, IsGibbsState β (P z))
      (he : ∀ x z, P (movePair x z) = translate x (P z)) :
      ∀ᵐ z ∂π.toMeasure, P z = ρ.val := by
    have hb := hu _ (gibbs_mixture (measurable_event_of_continuous hf) π hg)
      (fun j hj => invariant_barycenter hc hf he (Pi.single_eq_of_ne hj.symm 1))
    rw [← hb]
    exact ae_eq_of_pure hf hg (hb.symm ▸ hp)
  have h₁ := h (continuous_subtypeVal.comp continuous_fst)
    (fun z => z.1.property) (fun _ _ => rfl)
  have h₂ := h (continuous_subtypeVal.comp continuous_snd)
    (fun z => z.2.property) (fun _ _ => rfl)
  have hid : id =ᵐ[π.toMeasure] (fun _ => (ρ,ρ)) := by
    filter_upwards [h₁,h₂] with z hz hw
    exact Prod.ext (Subtype.ext hz) (Subtype.ext hw)
  have he : π.toMeasure.map id = π.toMeasure.map (fun _ => (ρ,ρ)) := Measure.map_congr hid
  rwa [Measure.map_id,Measure.map_const,measure_univ,one_smul] at he

theorem tendsto_empirical (hp : IsPureGibbsState β ρ.val)
    (hu : ∀ ν, IsGibbsState β ν →
      (∀ j : Fin 3, j ≠ k → translate (Pi.single j 1) ν = ν) → ν = ρ.val)
    (u v : ℕ → State N β) :
    Tendsto (fun L => empirical k L (u L) (v L)) atTop
      (𝓝 (⟨Measure.dirac (ρ,ρ),inferInstance⟩ : ProbabilityMeasure _)) :=
  tendsto_nhds_of_unique_mapClusterPt fun _ hc => Subtype.ext (empirical_dirac hp hu hc)

theorem average_uniform (hp : IsPureGibbsState β ρ.val)
    (hu : ∀ ν, IsGibbsState β ν →
      (∀ j : Fin 3, j ≠ k → translate (Pi.single j 1) ν = ν) → ν = ρ.val)
    {F : State N β × State N β → ℝ} (hf : Continuous F) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ L in atTop, ∀ μ ν : State N β,
      |(∑ x ∈ face k L, F (moved x μ, moved x ν)) / ((face k L).card : ℝ) - F (ρ,ρ)| ≤ δ := by
  classical
  let Q (L : ℕ) (μ ν : State N β) :=
    |(∑ x ∈ face k L, F (moved x μ, moved x ν)) / ((face k L).card : ℝ) - F (ρ,ρ)| ≤ δ
  have hw (L) : ∃ μ ν, Q L μ ν → ∀ a b, Q L a b := by
    by_cases h : ∀ a b, Q L a b
    · exact ⟨ρ,ρ,fun _ => h⟩
    push Not at h
    obtain ⟨a,b,hn⟩ := h
    exact ⟨a,b,fun h => (hn h).elim⟩
  choose u v huv using hw
  let G : C(State N β × State N β,ℝ) := ⟨F,hf⟩
  have h := (ProbabilityMeasure.continuous_integral_continuousMap G).continuousAt.tendsto.comp
    (tendsto_empirical hp hu u v)
  change Tendsto (fun L => ∫ z, F z ∂(empirical k L (u L) (v L)).toMeasure) atTop
    (𝓝 (∫ z, F z ∂Measure.dirac (ρ,ρ))) at h
  simp only [integral_dirac,integral_empirical _ _ _ _ hf] at h
  filter_upwards [Metric.tendsto_nhds.mp h δ hδ] with L hL
  exact huv L (by rw [Real.dist_eq] at hL; exact hL.le)

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface
end
