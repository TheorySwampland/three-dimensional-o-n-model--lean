module

public import ONModel3D.StatisticalMechanics.Directional.Cluster
public import ONModel3D.StatisticalMechanics.Directional.Typical
public import ONModel3D.StatisticalMechanics.Directional.MixLimit
public import ONModel3D.StatisticalMechanics.Directional.Equality

/-! One measurable reconstruction kernel for all the original Gibbs
states. Use a fixed exterior for the kernel and pass to the same
posterior limit in the finite mixture identity for each initial Gibbs
state. The exceptional records may depend on that state. This proves
the full-lattice assertion of ising-ii/random.md, lines 32 and 112–114. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional

open Filter
open scoped Topology

open MeasureTheory
open scoped InnerProductSpace

variable {N : ℕ+} {β : ℝ}

namespace Channel

variable (M : Channel N β) {U B S : Finset Site} {i j : Site} {b b' : Boundary N}
    {σ τ : SpinConfiguration N} {F : SpinConfiguration N → ℝ}
    {μ ν : ProbabilityMeasure (SpinConfiguration N)}

open ProbabilityTheory InformationTheory

theorem ae_unique_posterior (hb : 0 ≤ β) (μ : ProbabilityMeasure (SpinConfiguration N)) :
    ∀ᵐ z ∂(M.reports μ).toMeasure, ∃! ν, M.IsPosterior z ν := by
  filter_upwards [M.ae_regular hb μ] with z hz
  obtain ⟨ρ,hρ⟩ := M.exists_posterior z
  exact ⟨ρ,hρ,fun _ h => M.posterior_unique hb hz h hρ⟩

theorem limit_of_gibbs (hb : 0 ≤ β) (hg : IsGibbsState β μ) {z : M.Record}
    (hz : M.Regular z) (hν : M.IsPosterior z ν) :
    Tendsto (fun n => (M.post (box n) μ z).law) atTop (𝓝 ν) := by
  refine M.tendsto_posterior (fun _ h => M.posterior_unique hb hz h hν) fun B => ?_
  filter_upwards [eventually_subset_box B] with n hn
  exact M.resolves_of_gibbs hn z hg

theorem limit_of_boundary (hb : 0 ≤ β) (σ : ℕ → SpinConfiguration N) {z : M.Record}
    (hz : M.Regular z) (hν : M.IsPosterior z ν) :
    Tendsto (fun n => (M.post (box n) (updateLaw β (box n) (σ n)) z).law) atTop (𝓝 ν) := by
  refine M.tendsto_posterior (fun _ h => M.posterior_unique hb hz h hν) fun B => ?_
  filter_upwards [eventually_subset_box B] with n hn
  exact M.resolves_of_boundary hn z (σ n)

theorem decoder (hb : 0 ≤ β) :
    ∃ K : Kernel M.Record (SpinConfiguration N), IsMarkovKernel K ∧
      (∀ z, M.Regular z → ∀ ρ, M.IsPosterior z ρ → K z = ρ.toMeasure) ∧
      ∀ μ : ProbabilityMeasure (SpinConfiguration N), IsGibbsState β μ →
        K ∘ₘ (M.reports μ).toMeasure = μ.toMeasure := by
  obtain ⟨s⟩ := nonempty_of_isProbabilityMeasure (sphereLaw N)
  let σ : SpinConfiguration N := fun _ => s
  let f := fun (n : ℕ) (z : M.Record) => (M.post (box n) (updateLaw β (box n) σ) z).law
  have hf (n : ℕ) : Measurable (f n) := M.measurable_depends (M.post_depends _ _)
  obtain ⟨K,hK,h⟩ := exists_decoder f hf (updateLaw β ∅ σ)
  have hlim (z : M.Record) (hz : M.Regular z) (ρ) (hρ : M.IsPosterior z ρ) :
      K z = ρ.toMeasure := h z ρ (M.limit_of_boundary hb (fun _ => σ) hz hρ)
  refine ⟨K,hK,hlim,?_⟩
  intro μ hg
  let : IsMarkovKernel K := hK
  refine mix_limit (M.reports μ).toMeasure μ K (fun n z => (M.post (box n) μ z).law)
    (fun n => M.measurable_depends (M.post_depends _ _)) ?_
    (fun n => M.integral_post (box n) μ)
  filter_upwards [M.ae_regular hb μ] with z hz
  obtain ⟨ρ,hρ⟩ := M.exists_posterior z
  exact ⟨ρ,M.limit_of_gibbs hb hg hz hρ,hlim z hz ρ hρ⟩

theorem exact_information (hb : 0 ≤ β) (hg : IsGibbsState β μ) (hg' : IsGibbsState β ν) :
    klDiv (M.reports μ).toMeasure (M.reports ν).toMeasure = klDiv μ.toMeasure ν.toMeasure ∧
    tvDist (M.reports μ).toMeasure (M.reports ν).toMeasure = tvDist μ.toMeasure ν.toMeasure := by
  obtain ⟨K,hK,_,h⟩ := M.decoder hb
  let : IsMarkovKernel K := hK
  exact information_eq M.observeKernel K (P := μ.toMeasure) (Q := ν.toMeasure) (h μ hg) (h ν hg')

theorem eq_iff_report (hb : 0 ≤ β) (hg : IsGibbsState β μ) (hg' : IsGibbsState β ν) :
    μ = ν ↔ M.reports μ = M.reports ν := by
  refine ⟨congrArg M.reports, ?_⟩
  intro hr
  obtain ⟨K,_,_,h⟩ := M.decoder hb
  apply ProbabilityMeasure.toMeasure_injective
  rw [← h μ hg,← h ν hg', hr]

end Channel

end QFTModel.ONModel3D.StatisticalMechanics.Directional
end
