module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.FreeVolume
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Plus

/-! The two-component free thermodynamic limit for every nonnegative
inverse temperature. No assumption about uniqueness of Gibbs laws enters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace XY

open scoped ComplexConjugate

variable {Λ S : Finset Site} {β γ : ℝ}
  {μ ν : ProbabilityMeasure (SpinConfiguration 2)}
  {ι κ : Type*} {l : Filter ι} {m : Filter κ}
  {Ω : ι → Finset Site} {Δ : κ → Finset Site}

theorem readings_le_free_cluster (hβ : 0 ≤ β) (hle : β ≤ γ)
    (hs : S ⊆ Λ) (hΩ : ∀ T : Finset Site, ∀ᶠ i in l, T ⊆ Ω i)
    (hν : MapClusterPt ν l (fun i => freeLaw γ (Ω i))) (p : Charge ↥S) (z : Circle) :
    readings (freeLaw β Λ) (observe (chargeTest p z)) ≤ readings ν (observe (chargeTest p 1)) :=
  (isClosed_le continuous_const
    (ProbabilityMeasure.continuous_integral_continuousMap (observe (chargeTest p 1)))).mem_of_mapClusterPt
    hν ((hΩ Λ).mono fun _ hi => readings_free_le hβ hle hs hi p z)

theorem free_cluster_le (hβ : 0 ≤ β) (hle : β ≤ γ)
    (hΔ : ∀ T : Finset Site, ∀ᶠ i in m, T ⊆ Δ i)
    (hμ : MapClusterPt μ m (fun i => freeLaw β (Δ i)))
    (hΩ : ∀ T : Finset Site, ∀ᶠ i in l, T ⊆ Ω i)
    (hν : MapClusterPt ν l (fun i => freeLaw γ (Ω i))) (p : Charge ↥S) (z : Circle) :
    readings μ (observe (chargeTest p z)) ≤ readings ν (observe (chargeTest p 1)) :=
  (isClosed_le (ProbabilityMeasure.continuous_integral_continuousMap
    (observe (chargeTest p z))) continuous_const).mem_of_mapClusterPt
    hμ ((hΔ S).mono fun _ hi => readings_le_free_cluster hβ hle hi hΩ hν p z)

theorem free_cluster_real (hβ : 0 ≤ β)
    (hΩ : ∀ T : Finset Site, ∀ᶠ i in l, T ⊆ Ω i)
    (hν : MapClusterPt ν l (fun i => freeLaw β (Ω i))) (p : Charge ↥S) :
    (moment ν p).im = 0 := by
  obtain ⟨z,hz⟩ := exists_align (moment ν p)
  have h := free_cluster_le hβ le_rfl hΩ hν hΩ hν p z
  rw [readings_charge,readings_charge_one,hz,Complex.ofReal_re] at h
  exact im_eq_zero_of_norm_le h

theorem free_cluster_eq (hβ : 0 ≤ β)
    (hΔ : ∀ T : Finset Site, ∀ᶠ i in m, T ⊆ Δ i)
    (hμ : MapClusterPt μ m (fun i => freeLaw β (Δ i)))
    (hΩ : ∀ T : Finset Site, ∀ᶠ i in l, T ⊆ Ω i)
    (hν : MapClusterPt ν l (fun i => freeLaw β (Ω i))) : μ = ν := by
  apply ext_of_moment
  intro S p
  apply Complex.ext
  · rw [← readings_charge_one,← readings_charge_one]
    exact le_antisymm (free_cluster_le hβ le_rfl hΔ hμ hΩ hν p 1)
      (free_cluster_le hβ le_rfl hΩ hν hΔ hμ p 1)
  · rw [free_cluster_real hβ hΔ hμ,free_cluster_real hβ hΩ hν]

theorem exists_free_cluster (β : ℝ) :
    ∃ ν, MapClusterPt ν atTop (fun r => freeLaw β (box r)) := by
  obtain ⟨ν,φ,hφ,hν⟩ := CompactSpace.tendsto_subseq (fun r => freeLaw β (box r))
  exact ⟨ν,hν.mapClusterPt.of_comp hφ.tendsto_atTop⟩

def freeState (β : ℝ) : ProbabilityMeasure (SpinConfiguration 2) :=
  (exists_free_cluster β).choose

theorem freeState_cluster (β : ℝ) :
    MapClusterPt (freeState β) atTop (fun r => freeLaw β (box r)) :=
  (exists_free_cluster β).choose_spec

theorem tendsto_freeLaw (hβ : 0 ≤ β) (hΩ : ∀ T : Finset Site, ∀ᶠ i in l, T ⊆ Ω i) :
    Tendsto (fun i => freeLaw β (Ω i)) l (𝓝 (freeState β)) :=
  tendsto_nhds_of_unique_mapClusterPt fun _ hμ =>
    free_cluster_eq hβ hΩ hμ eventually_subset_box (freeState_cluster β)

theorem freeState_free (hβ : 0 ≤ β) : IsFreeBoundaryState β (freeState β) :=
  (isFreeBoundaryState_iff_tendsto β _ (fun _ => aligned)).mpr
    (tendsto_freeLaw hβ eventually_subset_box)

theorem freeState_gibbs (β : ℝ) : IsGibbsState β (freeState β) :=
  gibbs_of_volume_cluster (β := β) (σ := fun _ => aligned) (b := fun _ => 0)
    tendsto_const_nhds eventually_subset_box (freeState_cluster β)

theorem unique_free (hβ : 0 ≤ β) :
    ∃! ν : ProbabilityMeasure (SpinConfiguration 2), IsFreeBoundaryState β ν :=
  ⟨freeState β,freeState_free hβ,fun _ h => free_unique h (freeState_free hβ)⟩

theorem free_moment_real (hβ : 0 ≤ β) (p : Charge ↥S) :
    (moment (freeState β) p).im = 0 :=
  free_cluster_real hβ eventually_subset_box (freeState_cluster β) p

theorem free_moment_mono (hβ : 0 ≤ β) (hle : β ≤ γ) (p : Charge ↥S) :
    (moment (freeState β) p).re ≤ (moment (freeState γ) p).re := by
  rw [← readings_charge_one,← readings_charge_one]
  exact free_cluster_le hβ hle eventually_subset_box (freeState_cluster β)
    eventually_subset_box (freeState_cluster γ) p 1


/-- The fixed-origin free-cube assertion at the two-component threshold. -/
theorem exists_unique_critical_free_state_two :
    ∃! ν : ProbabilityMeasure (SpinConfiguration 2), IsFreeBoundaryState (criticalBeta 2) ν :=
  unique_free (criticalBeta_nonneg 2)

end XY

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
