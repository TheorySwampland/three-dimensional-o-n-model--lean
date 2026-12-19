module

public import ONModel3D.StatisticalMechanics.FiniteDLR
import Mathlib.Topology.Ultrafilter

/-! Stability of the DLR identities under local weak limits, also when the
temperature and all exterior data vary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {ι : Type*} {l : Filter ι} {t : ι → ℝ}
  {u : ι → ProbabilityMeasure (SpinConfiguration N)}

/-- Weak convergence allows a jointly continuous test with a convergent parameter.
Compactness of the spin product gives uniform convergence in the spin argument. -/
theorem tendsto_integral_joint {X : Type*} [TopologicalSpace X] {a : ι → X} {x : X}
    (ha : Tendsto a l (𝓝 x)) (hu : Tendsto u l (𝓝 ν))
    (G : C(X × SpinConfiguration N, ℝ)) :
    Tendsto (fun i => ∫ σ, G (a i, σ) ∂(u i).toMeasure) l
      (𝓝 (∫ σ, G (x, σ) ∂ν.toMeasure)) := by
  have hfix := ((ProbabilityMeasure.continuous_integral_continuousMap
    (G.curry x)).tendsto ν).comp hu
  have hd : Tendsto (fun i => ∫ σ, (G.curry (a i) - G.curry x) σ ∂(u i).toMeasure) l
      (𝓝 0) := by
    refine squeeze_zero_norm (a := fun i => ‖G.curry (a i) - G.curry x‖) (fun i => ?_)
      (tendsto_iff_norm_sub_tendsto_zero.mp ((G.curry.continuous.tendsto _).comp ha))
    simpa using
      norm_integral_le_of_norm_le_const (μ := (u i).toMeasure)
        (f := fun σ => (G.curry (a i) - G.curry x) σ)
        (Eventually.of_forall (G.curry (a i) - G.curry x).norm_coe_le_norm)
  have h := hd.add hfix
  rw [zero_add] at h
  refine h.congr' (Eventually.of_forall fun i => ?_)
  simp only [Function.comp_apply, ContinuousMap.sub_apply]
  rw [integral_sub ((G.curry (a i)).continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
    ((G.curry x).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)), sub_add_cancel]
  rfl

/-- Pass a resampling identity to the limit when it holds eventually for each region. -/
theorem gibbs_of_eventually_resample [l.NeBot] (ht : Tendsto t l (𝓝 β))
    (hu : Tendsto u l (𝓝 ν))
    (he : ∀ (Λ S : Finset Site) (F : C(Pattern N S, ℝ)), ∀ᶠ i in l,
      (∫ σ, observe F σ ∂(u i).toMeasure) =
        ∫ σ, resample (t i) Λ (observe F) σ ∂(u i).toMeasure) :
    IsGibbsState β ν := by
  rw [isGibbsState_iff]
  intro Λ S F
  have hleft := (tendsto_iff_observe.mp hu S F).congr' (he Λ S F)
  exact tendsto_nhds_unique hleft
    (tendsto_integral_joint ht hu ⟨_, continuous_resample_joint Λ (observe F)⟩)

theorem gibbs_of_tendsto [l.NeBot] (ht : Tendsto t l (𝓝 β)) (hu : Tendsto u l (𝓝 ν))
    (hg : ∀ᶠ i in l, IsGibbsState (t i) (u i)) : IsGibbsState β ν :=
  gibbs_of_eventually_resample ht hu fun Λ S F => hg.mono fun _ hi => hi Λ S F

/-- The graph of the Gibbs correspondence is closed. -/
theorem isClosed_gibbs_graph (N : ℕ+) :
    IsClosed {p : ℝ × ProbabilityMeasure (SpinConfiguration N) | IsGibbsState p.1 p.2} := by
  apply isClosed_of_closure_subset
  intro p hp
  have hn := mem_closure_iff_nhdsWithin_neBot.mp hp
  exact gibbs_of_tendsto (continuous_fst.continuousWithinAt)
    (continuous_snd.continuousWithinAt) self_mem_nhdsWithin

variable {Ω : ι → Finset Site} {b : ι → Site → SpinSpace N}
  {σ : ι → SpinConfiguration N}

/-- All local limits of exhausting finite volumes obey the DLR equations.
There is no bound or compatibility requirement on the boundary and extension data. -/
theorem gibbs_of_volume_tendsto [l.NeBot] (ht : Tendsto t l (𝓝 β))
    (hΩ : ∀ S : Finset Site, ∀ᶠ i in l, S ⊆ Ω i)
    (hu : Tendsto (fun i => volumeLaw (t i) (Ω i) (b i) (σ i)) l (𝓝 ν)) :
    IsGibbsState β ν := by
  apply gibbs_of_eventually_resample ht hu
  intro Λ S F
  filter_upwards [hΩ (neighborhood Λ)] with i hi
  exact integral_resample_of_interior (t i) hi (b i) (σ i) (observe F)

theorem gibbs_of_volume_cluster (ht : Tendsto t l (𝓝 β))
    (hΩ : ∀ S : Finset Site, ∀ᶠ i in l, S ⊆ Ω i)
    (hu : MapClusterPt ν l (fun i => volumeLaw (t i) (Ω i) (b i) (σ i))) :
    IsGibbsState β ν := by
  obtain ⟨U,hU,hu'⟩ := mapClusterPt_iff_ultrafilter.mp hu
  exact gibbs_of_volume_tendsto (ht.mono_left hU) (fun S => (hΩ S).filter_mono hU) hu'

/-- The local test formulation does not require postulating a weak limit separately. -/
theorem gibbs_of_local_limit [l.NeBot] (ht : Tendsto t l (𝓝 β))
    (hΩ : ∀ S : Finset Site, ∀ᶠ i in l, S ⊆ Ω i)
    (hu : ∀ (S : Finset Site) (F : C(Pattern N S, ℝ)),
      Tendsto (fun i => finiteExpectation (t i) (Ω i) (b i)
        (fun η => observe F (fillRegion (Ω i) (σ i) η))) l
          (𝓝 (∫ τ, observe F τ ∂ν.toMeasure))) : IsGibbsState β ν := by
  refine gibbs_of_volume_tendsto (b := b) (σ := σ) ht hΩ (tendsto_iff_observe.mpr ?_)
  intro S F
  exact (hu S F).congr' (Eventually.of_forall fun _ => (integral_volumeLaw _ _ _ _ _).symm)

/-- Every free-box limit, if it exists, is Gibbs. -/
theorem free_isGibbs (hν : IsFreeBoundaryState β ν) : IsGibbsState β ν := by
  obtain ⟨s⟩ := nonempty_of_isProbabilityMeasure (sphereLaw N)
  exact gibbs_of_volume_tendsto tendsto_const_nhds eventually_subset_box
    ((isFreeBoundaryState_iff_tendsto β ν (fun _ _ => s)).mp hν)

/-- Subsequential compactness with the DLR property for the same subsequence and
every continuous test, without selecting the outside data. -/
theorem exists_gibbs_subseq {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 β))
    {Ω : ℕ → Finset Site} (hΩ : ∀ S : Finset Site, ∀ᶠ i in atTop, S ⊆ Ω i)
    (b : ℕ → Site → SpinSpace N) (σ : ℕ → SpinConfiguration N) :
    ∃ (ν : ProbabilityMeasure (SpinConfiguration N)) (φ : ℕ → ℕ),
      StrictMono φ ∧ IsGibbsState β ν ∧
        Tendsto (fun j => volumeLaw (t (φ j)) (Ω (φ j)) (b (φ j)) (σ (φ j))) atTop (𝓝 ν) := by
  obtain ⟨ν,φ,hφ,hν⟩ :=
    CompactSpace.tendsto_subseq fun i => volumeLaw (t i) (Ω i) (b i) (σ i)
  exact ⟨ν, φ, hφ, gibbs_of_volume_cluster ht hΩ
    (hν.mapClusterPt.of_comp hφ.tendsto_atTop), hν⟩

/-- At every inverse temperature one subsequence of the centered free cubes
converges on all continuous cylinder tests to a Gibbs state. -/
theorem exists_free_gibbs_subseq (N : ℕ+) (β : ℝ) :
    ∃ (ν : ProbabilityMeasure (SpinConfiguration N)) (φ : ℕ → ℕ),
      StrictMono φ ∧ IsGibbsState β ν ∧ ∀ (S : Finset Site) (F : C(Pattern N S, ℝ)),
        Tendsto (fun j => freeExpectation β (φ j) S F) atTop
          (𝓝 (∫ τ, F (fun i => τ i.val) ∂ν.toMeasure)) := by
  obtain ⟨s⟩ := nonempty_of_isProbabilityMeasure (sphereLaw N)
  obtain ⟨ν,φ,hφ,hg,hu⟩ := exists_gibbs_subseq (β := β) tendsto_const_nhds
    eventually_subset_box (fun _ => 0) (fun _ _ => s)
  refine ⟨ν, φ, hφ, hg, fun S F => (tendsto_iff_observe.mp hu S F).congr' ?_⟩
  exact hφ.tendsto_atTop.eventually (eventually_integral_free β (fun _ _ => s) S F)

theorem exists_gibbs (N : ℕ+) (β : ℝ) :
    ∃ ν : ProbabilityMeasure (SpinConfiguration N), IsGibbsState β ν := by
  obtain ⟨ν,_,_,hg,_⟩ := exists_free_gibbs_subseq N β
  exact ⟨ν,hg⟩

/-- Apply compactness to the exact threshold in the question. -/
theorem exists_critical_gibbs_subseq (N : ℕ+) :
    ∃ (ν : ProbabilityMeasure (SpinConfiguration N)) (φ : ℕ → ℕ),
      StrictMono φ ∧ IsGibbsState (criticalBeta N) ν ∧
        ∀ (S : Finset Site) (F : C(Pattern N S, ℝ)),
          Tendsto (fun j => freeExpectation (criticalBeta N) (φ j) S F) atTop
            (𝓝 (∫ τ, F (fun i => τ i.val) ∂ν.toMeasure)) :=
  exists_free_gibbs_subseq N (criticalBeta N)

end QFTModel.ONModel3D.StatisticalMechanics
end
