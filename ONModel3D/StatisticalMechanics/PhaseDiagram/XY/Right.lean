module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Plus
public import ONModel3D.StatisticalMechanics.Window

/-! Right continuity of the aligned state, including a joint limit in
inverse temperature and volume and convergence in each fixed window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace XY

open scoped ComplexConjugate

variable {β : ℝ} {ι : Type*} {l : Filter ι} {t : ι → ℝ}
  {Ω : ι → Finset Site} {u : ι → ProbabilityMeasure (SpinConfiguration 2)}

theorem tendsto_plus_of_comparison (hβ : 0 ≤ β)
    (hg : ∀ μ, MapClusterPt μ l u → IsGibbsState β μ)
    (hc : ∀ S : Finset Site, ∀ p : Charge ↥S, ∀ᶠ i in l,
      readings (plusState β) (observe (chargeTest p 1)) ≤
        readings (u i) (observe (chargeTest p 1))) :
    Tendsto u l (𝓝 (plusState β)) := by
  apply tendsto_nhds_of_unique_mapClusterPt
  intro μ hμ
  have h := hg μ hμ
  apply (plus_dominates β).ext hβ (plus_gibbs β) h
  intro S p
  apply le_antisymm (plus_dominates β β hβ le_rfl μ h S p 1)
  exact (isClosed_le continuous_const
    (ProbabilityMeasure.continuous_integral_continuousMap (observe (chargeTest p 1)))).mem_of_mapClusterPt
      hμ (hc S p)

theorem tendsto_plusState_right (hβ : 0 ≤ β) (ht : Tendsto t l (𝓝 β))
    (hle : ∀ᶠ i in l, β ≤ t i) :
    Tendsto (fun i => plusState (t i)) l (𝓝 (plusState β)) := by
  apply tendsto_plus_of_comparison hβ
  · intro μ hμ
    obtain ⟨U,hU,hu⟩ := mapClusterPt_iff_ultrafilter.mp hμ
    exact gibbs_of_tendsto (ht.mono_left hU) hu (Eventually.of_forall fun i => plus_gibbs (t i))
  · intro S p
    exact hle.mono fun i hi =>
      plus_dominates (t i) β hβ hi _ (plus_gibbs β) S p 1

theorem rightContinuous_plusState (hβ : 0 ≤ β) : ContinuousWithinAt plusState (Set.Ici β) β :=
  tendsto_plusState_right hβ nhdsWithin_le_nhds self_mem_nhdsWithin

theorem rightContinuous_magnetization (hβ : 0 ≤ β) :
    ContinuousWithinAt (spontaneousMagnetization 2) (Set.Ici β) β := by
  have h := ((continuous_magnetization 2).norm.tendsto _).comp (rightContinuous_plusState hβ)
  rw [plus_length hβ] at h
  exact h.congr' (mem_of_superset self_mem_nhdsWithin fun _ hi => plus_length (hβ.trans hi))

theorem tendsto_plusLaw_right (hβ : 0 ≤ β) (ht : Tendsto t l (𝓝 β))
    (hle : ∀ᶠ i in l, β ≤ t i) (hΩ : ∀ S : Finset Site, ∀ᶠ i in l, S ⊆ Ω i) :
    Tendsto (fun i => plusLaw (t i) (Ω i)) l (𝓝 (plusState β)) := by
  apply tendsto_plus_of_comparison hβ
  · exact fun _ h => gibbs_of_volume_cluster (b := fun _ x => (aligned x).val)
      (σ := fun _ => aligned) ht hΩ h
  · intro S p
    filter_upwards [hle,hΩ S] with i hi hs
    exact charge_le_plus hβ hi (plus_gibbs β) hs p 1

theorem plusLaw_window_right [l.NeBot] (hβ : 0 ≤ β) (ht : Tendsto t l (𝓝 β))
    (hle : ∀ᶠ i in l, β ≤ t i) (hΩ : ∀ S : Finset Site, ∀ᶠ i in l, S ⊆ Ω i)
    (Λ : Finset Site) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ F : Pattern 2 Λ → ℝ, Measurable F → (∀ η, ‖F η‖ ≤ C) →
      ‖(∫ σ, F (fun k => σ k.val) ∂(plusLaw (t i) (Ω i)).toMeasure) -
        (∫ σ, F (fun k => σ k.val) ∂(plusState β).toMeasure)‖ < ε :=
  eventually_forall_volume_window (b := fun _ x => (aligned x).val) (σ := fun _ => aligned)
    ht hΩ (tendsto_plusLaw_right hβ ht hle hΩ) Λ C hε

end XY

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
