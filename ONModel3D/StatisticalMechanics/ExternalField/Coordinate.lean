module

public import ONModel3D.StatisticalMechanics.ExternalField.Window
public import ONModel3D.StatisticalMechanics.ExternalField.Transverse
public import ONModel3D.StatisticalMechanics.ExternalField.Recovery.Result
public import ONModel3D.StatisticalMechanics.ExternalField.Kernel.Torus
public import ONModel3D.StatisticalMechanics.ExternalField.Removal.Power

/-! The stationary state of a positive field along a coordinate. The common
law of the other components fixes every competing Gibbs law, first among
stationary states, then among bounded components and free limits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.ExternalField

open Filter MeasureTheory
open scoped InnerProductSpace NNReal Topology

open QuantumFieldTheory.SpinField.Critical
open QuantumFieldTheory.SpinField.Critical.Activation (fieldState)
open PhaseDiagram

variable {N : ℕ+} {β h : ℝ} {a e : Fin N} {μ ν : ProbabilityMeasure (SpinConfiguration N)}

theorem exists_stationary (β : ℝ) (e : Fin N) (h : ℝ) :
    ∃ μ : ProbabilityMeasure (SpinConfiguration N),
      IsTranslationInvariant μ ∧ IsFieldGibbs β (unit e) h μ := by
  obtain ⟨μ, hμ⟩ := exists_clusterPt_of_compactSpace
    (map (fun n => fieldState β (factorialCovering.map n) e h) atTop)
  exact ⟨μ, fieldGibbs_of_periodic_cluster factorialCovering hμ⟩

theorem eq_of_free_cluster (hβ : 0 < β) (hh : 0 < h) (hae : a ≠ e)
    (ht : IsTranslationInvariant μ) (hμ : IsFieldGibbs β (unit e) h μ)
    (hν : MapClusterPt ν atTop (freeLaw β (unit e) h)) : ν = μ :=
  Recovery.eq_of_positive hβ hh hae ht hμ (fieldGibbs_of_free_cluster hν)
    (positive_of_stationary hβ hh hae ht hμ hν).symm

theorem stationary_unique (hβ : 0 < β) (hh : 0 < h) (hae : a ≠ e)
    (ht : IsTranslationInvariant μ) (hμ : IsFieldGibbs β (unit e) h μ)
    (hs : IsTranslationInvariant ν) (hν : IsFieldGibbs β (unit e) h ν) : ν = μ := by
  obtain ⟨η, hη⟩ := exists_clusterPt_of_compactSpace (map (freeLaw β (unit e) h) atTop)
  exact (eq_of_free_cluster hβ hh hae hs hν hη).symm.trans
    (eq_of_free_cluster hβ hh hae ht hμ hη)

theorem tendsto_free (hβ : 0 < β) (hh : 0 < h) (hae : a ≠ e)
    (ht : IsTranslationInvariant μ) (hμ : IsFieldGibbs β (unit e) h μ) :
    Tendsto (freeLaw β (unit e) h) atTop (𝓝 μ) :=
  isCompact_univ.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall fun _ => Set.mem_univ _)
    fun _ _ hν => eq_of_free_cluster hβ hh hae ht hμ hν

theorem selected_unit (hβ : 0 < β) (hh : 0 < h) (hae : a ≠ e)
    (ht : IsTranslationInvariant μ) (hμ : IsFieldGibbs β (unit e) h μ) :
    IsSelected β (unit e) h μ where
  stationary := ht
  gibbs := hμ
  unique _ hs hν := stationary_unique hβ hh hae ht hμ hs hν
  dominated _ hν _ hc := Recovery.eq_of_positive hβ hh hae ht hμ hν
    (positive_of_le hβ hh hae ht hμ hν hc)
  free := tendsto_free hβ hh hae ht hμ
  transverse := transverse_of_free hβ.le hh hae (tendsto_free hβ hh hae ht hμ) fun U hU =>
    stationary_unique hβ hh hae ht hμ (stationary_rotate U ht) (hU ▸ hμ.rotate U)

/-- Every direction of a positive field selects one state when a transverse axis exists. -/
theorem exists_selected (hN : 2 ≤ N.val) (hβ : 0 < β) (hh : 0 < h) (e : Spin N) :
    ∃ μ, IsSelected β e h μ := by
  let i : Fin N := ⟨0, N.pos⟩
  let j : Fin N := ⟨1, hN⟩
  have hij : j ≠ i := by simp [i, j, Fin.ext_iff]
  obtain ⟨μ, ht, hμ⟩ := exists_stationary β i h
  obtain ⟨U, rfl⟩ := exists_rotate_unit i e
  exact ⟨rotateLaw U μ, (selected_unit hβ hh hij ht hμ).rotate U⟩

end QFTModel.ONModel3D.StatisticalMechanics.ExternalField
end
