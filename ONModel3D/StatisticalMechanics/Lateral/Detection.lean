module

public import ONModel3D.StatisticalMechanics.Lateral.Composition
public import ONModel3D.StatisticalMechanics.Lateral.Period
public import ONModel3D.StatisticalMechanics.Lateral.Adjacent
public import ONModel3D.StatisticalMechanics.Lateral.Probe

/-! Detecting the stationary reference law by antisymmetric adjacent
readings, ising-ii/lateral.md, line 30, and os/vector/surface.md,
lines 78–88. The purity used here is with respect to all Gibbs laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Lateral

open Filter MeasureTheory
open scoped Topology

open Prism Prism.Spectrum LayerChain

variable {N : ℕ+} {S B : Finset Site} {k : Fin 3} {β : ℝ}
  {μ ν : ProbabilityMeasure (SpinConfiguration N)}

theorem reflected_eq (hβ : 0 < β) (hg : IsGibbsState β μ) (k : Fin 3)
    (h : ∀ S : Finset Site, (∀ y ∈ S, y k = 0) → ∀ a d : C(Pattern N S,ℝ),
      response μ (probe β k a d) 0 = 0) : reflected k μ = μ := by
  symm
  apply eq_of_insertion hβ hg (gibbs_reflected hg k) k
  intro S hS a d
  let F (a d : C(Pattern N S,ℝ)) := readTest k (insertion β a d) 0
  have hh := h S hS a d
  rw [response,translate_zero] at hh
  have he : (∫ σ, F a d σ ∂μ.toMeasure) = ∫ σ, F d a σ ∂μ.toMeasure := by
    apply sub_eq_zero.mp
    rw [← integral_sub
      ((F a d).continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
      ((F d a).continuous.integrable_of_hasCompactSupport (.of_compactSpace _))]
    exact hh
  have hm (σ : SpinConfiguration N) : F a d (mirror k σ) = F d a σ := by
    simp only [F,readTest_apply,mirror_shiftRead k hS,sub_zero,zero_add,sub_self]
    exact insertion_swap β a d _ _
  have hr : (∫ σ, F a d σ ∂μ.toMeasure) = ∫ σ, F a d σ ∂(reflected k μ).toMeasure := by
    rw [integral_reflected k μ (F a d).continuous]
    simp_rw [hm]
    exact he
  simpa only [F,readTest_apply,Pi.single_zero,zero_add] using hr

theorem eq_of_probes (hβ : 0 < β) (hm : IsGibbsState β μ)
    (hu : ∀ ρ, IsTranslationInvariant ρ → IsGibbsState β ρ → ρ = ν) (hp : IsPureGibbsState β ν)
    (h : ∀ (k : Fin 3) (S : Finset Site), (∀ y ∈ S, y k = 0) →
      ∀ (a d : C(Pattern N S,ℝ)) (x : Site), response μ (probe β k a d) x = 0) : μ = ν := by
  refine eq_of_two_step hm hu hp fun k => two_step_of_reflected k
    (reflected_eq hβ hm k (fun S hS a d => h k S hS a d 0)) ?_
  apply reflected_eq hβ (gibbs_translate hm _)
  intro S hS a d
  rw [response_translate]
  exact h k S hS a d _

theorem tendsto_of_probes {ι : Type*} {l : Filter ι}
    {u : ι → ProbabilityMeasure (SpinConfiguration N)} (hβ : 0 < β)
    (hg : ∀ᶠ i in l, IsGibbsState β (u i))
    (hu : ∀ ρ, IsTranslationInvariant ρ → IsGibbsState β ρ → ρ = ν) (hp : IsPureGibbsState β ν)
    (h : ∀ (k : Fin 3) (S : Finset Site), (∀ y ∈ S, y k = 0) →
      ∀ (a d : C(Pattern N S,ℝ)) (x : Site),
        Tendsto (fun i => response (u i) (probe β k a d) x) l (𝓝 0)) :
    Tendsto u l (𝓝 ν) := by
  apply tendsto_nhds_of_unique_mapClusterPt
  intro ρ hc
  refine eq_of_probes hβ ((isClosed_gibbs N β).mem_of_mapClusterPt hc hg) hu hp ?_
  intro k S hS a d x
  have hx := hc.continuousAt_comp (continuous_response (probe β k a d) x).continuousAt
  exact eq_of_nhds_neBot (hx.clusterPt.mono (h k S hS a d x))

end QFTModel.ONModel3D.StatisticalMechanics.Lateral
end
