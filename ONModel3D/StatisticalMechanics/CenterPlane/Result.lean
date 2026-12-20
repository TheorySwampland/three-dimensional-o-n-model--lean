module

public import ONModel3D.StatisticalMechanics.CenterPlane.Diamond
public import ONModel3D.StatisticalMechanics.CenterPlane.Cubic
public import ONModel3D.StatisticalMechanics.CenterPlane.Convergence
public import ONModel3D.StatisticalMechanics.PhaseDiagram.ContinuousDiagram

/-! Fixed-center free cubes. At stationary uniqueness the limit along any
sequence of radii tending to infinity is identified by one central coordinate
plane. This is the zero-magnetization case of center-plane/diamond.md (1),
using center-plane/short.md for the reference Markov property. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterPlane

open Filter MeasureTheory
open scoped Topology InnerProductSpace

open PhaseDiagram

variable {N : ℕ+} {β : ℝ} {k l : Fin 3} {D : Finset Site} {x : Site}
  {μ ν : ProbabilityMeasure (SpinConfiguration N)}
variable {r : ℕ → ℕ} {σ : ℕ → SpinConfiguration N}

theorem free_cluster_eq_of_plane (hN : 2 ≤ N.val) (hβ : 0 < β)
    (ht : IsTranslationInvariant ν) (hg : IsGibbsState β ν)
    (hu : ∀ ρ, IsTranslationInvariant ρ → IsGibbsState β ρ → ρ = ν)
    (hc : MapClusterPt μ atTop (fun n => volumeLaw β (box n) 0 (σ n)))
    (ha : AgreesOn μ.toMeasure ν.toMeasure (plane k)) : μ = ν := by
  have hμ : IsGibbsState β μ := gibbs_of_volume_cluster (t := fun _ => β)
    (Ω := box) (b := fun _ => 0) (σ := σ) tendsto_const_nhds eventually_subset_box hc
  have c (l : Fin 3) : Comparison β l μ ν :=
    ⟨hμ,hg,agreesOn_plane_of_free_cluster ht hg hu hc ha l,reflects_of_free_cluster l hc,
      positive_of_free_cluster l hc,ht,hu⟩
  exact eq_of_perpendicular hN hβ (by decide : (0:Fin 3) ≠ 1) (c 0) (c 1)

theorem tendsto_of_plane (hN : 2 ≤ N.val) (hβ : 0 < β)
    (ht : IsTranslationInvariant ν) (hg : IsGibbsState β ν)
    (hu : ∀ ρ, IsTranslationInvariant ρ → IsGibbsState β ρ → ρ = ν)
    (hr : Tendsto r atTop atTop) (hp : ConvergesOn β ν (plane k) r)
    (σ : ℕ → SpinConfiguration N) :
    Tendsto (fun i => volumeLaw β (box (r i)) 0 (σ (r i))) atTop (𝓝 ν) :=
  hp.tendsto hr σ fun _ hc ha =>
    free_cluster_eq_of_plane hN hβ ht hg hu (σ := σ) (MapClusterPt.of_comp hr hc) ha

theorem convergesOn_iff_plane (hN : 2 ≤ N.val) (hβ : 0 < β)
    (ht : IsTranslationInvariant ν) (hg : IsGibbsState β ν)
    (hu : ∀ ρ, IsTranslationInvariant ρ → IsGibbsState β ρ → ρ = ν)
    (hr : Tendsto r atTop atTop) (k : Fin 3) :
    ConvergesOn β ν Set.univ r ↔ ConvergesOn β ν (plane k) r := by
  refine ⟨fun h S _ => h S (Set.subset_univ _),?_⟩
  intro h S _ F
  obtain ⟨τ⟩ := nonempty_of_isProbabilityMeasure ν.toMeasure
  let a := fun _ : ℕ => τ
  exact ((tendsto_iff_observe.mp (tendsto_of_plane hN hβ ht hg hu hr h a)) S F).congr'
    ((eventually_integral_free β a S F).comp_tendsto hr)

theorem free_iff_plane_of_zero (hN : 2 ≤ N.val) (hβ : 0 < β)
    (hz : spontaneousMagnetization N β = 0) (k : Fin 3) :
    IsFreeBoundaryState β (isotropicState N β) ↔
      ConvergesOn β (isotropicState N β) (plane k) id := by
  obtain ⟨ht,hg,_⟩ := isotropicState_spec N β
  exact (free_iff_convergesOn_univ _ _).trans (convergesOn_iff_plane hN hβ ht hg
    (fun _ h₁ h₂ => stationary_eq_isotropic_of_zero hβ hz h₁ h₂) tendsto_id k)

theorem critical_free_iff_plane (hN : 2 ≤ N.val) (k : Fin 3) :
    IsFreeBoundaryState (criticalBeta N) (isotropicState N (criticalBeta N)) ↔
      ConvergesOn (criticalBeta N) (isotropicState N (criticalBeta N)) (plane k) id :=
  free_iff_plane_of_zero hN (criticalBeta_pos N) (zero_at_critical_of_two_le hN) k

theorem exists_unique_critical_free_state_of_plane (hN : 2 ≤ N.val)
    (hp : ConvergesOn (criticalBeta N) (isotropicState N (criticalBeta N)) (plane k) id) :
    ∃! ρ : ProbabilityMeasure (SpinConfiguration N), IsFreeBoundaryState (criticalBeta N) ρ :=
  let h := (critical_free_iff_plane hN k).mpr hp
  ⟨_,h,fun _ hρ => free_unique hρ h⟩

end QFTModel.ONModel3D.StatisticalMechanics.CenterPlane
end
