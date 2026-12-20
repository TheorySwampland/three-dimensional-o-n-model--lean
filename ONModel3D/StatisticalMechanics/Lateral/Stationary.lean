module

public import ONModel3D.StatisticalMechanics.Lateral.Detection
public import ONModel3D.StatisticalMechanics.Lateral.Bound

/-! The isotropic reference is seen in both normal directions under
two independent in-plane periods (ising-ii/lateral.md, lines 14–30).
The stronger entropy input of os/vector/surface.md, lines 73–96,
identifies the original law as well. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Lateral

open Filter MeasureTheory
open scoped Topology

open Prism Prism.Spectrum LayerChain

variable {N : ℕ+} {S B : Finset Site} {k : Fin 3} {β : ℝ}
  {μ ν : ProbabilityMeasure (SpinConfiguration N)}
variable {u v : Site}

theorem normal_limit (hβ : 0 < β) (hm : IsGibbsState β μ)
    (hu : ∀ ρ, IsTranslationInvariant ρ → IsGibbsState β ρ → ρ = ν)
    (hg : IsGibbsState β ν) (hp : IsPureGibbsState β ν)
    (hi : LinearIndependent ℤ ![u,v]) (ha : translate u μ = μ) (hb : translate v μ = μ)
    (hu₀ : u k = 0) (hv₀ : v k = 0) :
    Tendsto (fun z : ℤ => translate (Pi.single k z) μ) cofinite (𝓝 ν) := by
  apply tendsto_of_probes hβ (Eventually.of_forall fun z => gibbs_translate hm _) hu hp
  intro l S hS a d x
  simp only [response_translate]
  exact tendsto_normal hβ.le hu hg hm (LinearIndependent.pair_iff.mp hi) ha hb hu₀ hv₀ hS a d x

theorem eq_of_subarea (hβ : 0 < β) (hm : IsGibbsState β μ)
    (hu : ∀ ρ, IsTranslationInvariant ρ → IsGibbsState β ρ → ρ = ν)
    (hg : IsGibbsState β ν) (hp : IsPureGibbsState β ν)
    (hi : LinearIndependent ℤ ![u,v]) (ha : translate u μ = μ) (hb : translate v μ = μ)
    (he : Tendsto (fun L : ℕ => entropy β (box L) μ ν /
      (L:ℝ)^2) atTop (𝓝 0)) : μ = ν := by
  apply eq_of_probes hβ hm hu hp
  intro k S hS a d x
  obtain ⟨K,_,hk⟩ := probe_bound hβ.le hu hg hS a d
  have h : Sparse (translate x μ) (probe β k a d) := by
    refine sparse_of_le (V := move x (window k S)) (K := K) he ?_
    intro L M hh
    have hsub (z : Site) (hz : z ∈ move x (box L)) : move z (window k S) ⊆ box M := by
      obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hz
      change move (x+y) (window k S) ⊆ box M
      rw [add_comm,← move_move]
      exact hh y hy
    simpa only [move,Finset.sum_map,Equiv.coe_toEmbedding,Equiv.coe_addLeft,
      response_translate] using hk μ hm _ _ hsub
  have move_period (w : Site) (hw : translate w μ = μ) :
      translate w (translate x μ) = translate x μ := by
    rw [translate_add,add_comm,← translate_add,hw]
  have hz := zero_of_sparse_orbit (LinearIndependent.pair_iff.mp hi)
    (response_periodic (move_period u ha) (probe β k a d))
    (response_periodic (move_period v hb) (probe β k a d)) h
  rwa [response_translate,add_zero] at hz

end QFTModel.ONModel3D.StatisticalMechanics.Lateral
end
