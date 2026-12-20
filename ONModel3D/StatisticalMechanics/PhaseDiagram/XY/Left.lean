module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.FreeTranslation

/-! Left continuity of the two-component free state. The finite comparison
is uniform in the larger domain, so the temperature may vary with it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace XY

open scoped ComplexConjugate

variable {β : ℝ} {ι : Type*} {l : Filter ι} {t : ι → ℝ}
  {Ω : ι → Finset Site} {u : ι → ProbabilityMeasure (SpinConfiguration 2)}

theorem continuous_freeLaw (Λ : Finset Site) : Continuous (fun b => freeLaw b Λ) := by
  apply ProbabilityMeasure.continuous_iff_forall_continuousMap_continuous_integral.mpr
  intro F
  simp only [freeLaw,integral_volumeLaw]
  exact continuous_finiteExpectation (t := id) (b := fun _ => 0)
    (f := fun _ η => F (fillRegion Λ aligned η)) continuous_id continuous_const
    (F.continuous.comp ((continuous_fill Λ aligned).comp continuous_snd))

theorem tendsto_free_of_comparison (hβ : 0 ≤ β) (ht : Tendsto t l (𝓝 β))
    (hl : ∀ S Λ : Finset Site, S ⊆ Λ → ∀ p : Charge ↥S, ∀ᶠ i in l,
      readings (freeLaw (t i) Λ) (observe (chargeTest p 1)) ≤
        readings (u i) (observe (chargeTest p 1)))
    (hu : ∀ S : Finset Site, ∀ (p : Charge ↥S) (z : Circle), ∀ᶠ i in l,
      readings (u i) (observe (chargeTest p z)) ≤
        readings (freeState β) (observe (chargeTest p 1))) :
    Tendsto u l (𝓝 (freeState β)) := by
  apply tendsto_nhds_of_unique_mapClusterPt
  intro μ hμ
  obtain ⟨U,hU,hlim⟩ := mapClusterPt_iff_ultrafilter.mp hμ
  apply ext_of_moment
  intro S p
  have hc (z : Circle) : Continuous (fun ν => readings ν (observe (chargeTest p z))) :=
    ProbabilityMeasure.continuous_integral_continuousMap _
  have hb (z : Circle) : readings μ (observe (chargeTest p z)) ≤
      readings (freeState β) (observe (chargeTest p 1)) :=
    le_of_tendsto (((hc z).tendsto _).comp hlim) ((hu S p z).filter_mono hU)
  have ha : readings (freeState β) (observe (chargeTest p 1)) ≤
      readings μ (observe (chargeTest p 1)) := by
    refine le_of_tendsto (((hc 1).tendsto _).comp (tendsto_freeLaw hβ eventually_subset_box)) ?_
    filter_upwards [eventually_subset_box S] with r hr
    exact le_of_tendsto_of_tendsto
      (((hc 1).comp (continuous_freeLaw (box r))).tendsto β |>.comp (ht.mono_left hU))
      (((hc 1).tendsto _).comp hlim) ((hl S (box r) hr p).filter_mono hU)
  have he := (hb 1).antisymm ha
  rw [readings_charge_one,readings_charge_one] at he
  obtain ⟨z,hz⟩ := exists_align (moment μ p)
  have h := (hb z).trans ha
  rw [readings_charge,readings_charge_one,hz,Complex.ofReal_re] at h
  exact Complex.ext he ((im_eq_zero_of_norm_le h).trans (free_moment_real hβ p).symm)

theorem tendsto_freeLaw_left (hβ : 0 ≤ β) (ht : Tendsto t l (𝓝 β))
    (hb : ∀ᶠ i in l, t i ∈ Set.Icc 0 β) (hΩ : ∀ S : Finset Site, ∀ᶠ i in l, S ⊆ Ω i) :
    Tendsto (fun i => freeLaw (t i) (Ω i)) l (𝓝 (freeState β)) := by
  apply tendsto_free_of_comparison hβ ht
  · intro S Λ hs p
    filter_upwards [hb,hΩ Λ] with i hi h
    exact readings_free_le hi.1 le_rfl hs h p 1
  · intro S p z
    filter_upwards [hb,hΩ S] with i hi h
    exact readings_le_free_cluster hi.1 hi.2 h eventually_subset_box (freeState_cluster β) p z

theorem tendsto_freeState_left (hβ : 0 ≤ β) (ht : Tendsto t l (𝓝 β))
    (hb : ∀ᶠ i in l, t i ∈ Set.Icc 0 β) :
    Tendsto (fun i => freeState (t i)) l (𝓝 (freeState β)) := by
  apply tendsto_free_of_comparison hβ ht
  · intro S Λ hs p
    filter_upwards [hb] with i hi
    exact readings_le_free_cluster hi.1 le_rfl hs eventually_subset_box (freeState_cluster _) p 1
  · intro S p z
    filter_upwards [hb] with i hi
    exact free_cluster_le hi.1 hi.2 eventually_subset_box (freeState_cluster _)
      eventually_subset_box (freeState_cluster β) p z

theorem leftContinuous_freeState (hβ : 0 < β) :
    ContinuousWithinAt freeState (Set.Iic β) β := by
  refine tendsto_freeState_left (t := id) (l := 𝓝[≤] β) hβ.le nhdsWithin_le_nhds ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hβ)] with b hb hb'
  exact ⟨le_of_lt hb',hb⟩

theorem freeLaw_window_left [l.NeBot] (hβ : 0 ≤ β) (ht : Tendsto t l (𝓝 β))
    (hb : ∀ᶠ i in l, t i ∈ Set.Icc 0 β) (hΩ : ∀ S : Finset Site, ∀ᶠ i in l, S ⊆ Ω i)
    (Λ : Finset Site) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ F : Pattern 2 Λ → ℝ, Measurable F → (∀ η, ‖F η‖ ≤ C) →
      ‖(∫ σ, F (fun k => σ k.val) ∂(freeLaw (t i) (Ω i)).toMeasure) -
        (∫ σ, F (fun k => σ k.val) ∂(freeState β).toMeasure)‖ < ε :=
  eventually_forall_volume_window (b := fun _ => 0) (σ := fun _ => aligned)
    ht hΩ (tendsto_freeLaw_left hβ ht hb hΩ) Λ C hε

end XY

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
