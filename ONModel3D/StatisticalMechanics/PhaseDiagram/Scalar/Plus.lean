module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Endpoint
public import ONModel3D.StatisticalMechanics.PhaseDiagram.OneComponent

/-! The plus state and convergence of the full sequence of plus boxes,
continuity/scalar-phase/README.md, §1.3 and §6. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar

open Filter MeasureTheory
open scoped Topology
open QFTModel.ONModel3D.StatisticalMechanics.Ising
open QFTModel.ONModel3D.Ising (spinEquiv)

variable {β : ℝ}

def plus (β : ℝ) : ProbabilityMeasure (SpinConfiguration 1) :=
  (exists_stationary_plus (le_max_right β 0)).choose

private theorem plus_spec (hb : 0 ≤ β) :
    IsTranslationInvariant (plus β) ∧ IsGibbsState β (plus β) ∧
      readings (plus β) (siteProbe 0) = spontaneousMagnetization 1 β := by
  have h : IsTranslationInvariant (plus β) ∧ IsGibbsState (max β 0) (plus β) ∧
      readings (plus β) (siteProbe 0) = spontaneousMagnetization 1 (max β 0) := by
    rw [spontaneousMagnetization_eq_plus (le_max_right β 0)]
    exact (exists_stationary_plus (le_max_right β 0)).choose_spec
  rwa [max_eq_left hb] at h

theorem plus_stationary (hb : 0 ≤ β) : IsTranslationInvariant (plus β) :=
  (plus_spec hb).1

theorem plus_gibbs (hb : 0 ≤ β) : IsGibbsState β (plus β) :=
  (plus_spec hb).2.1

theorem plus_mean (hb : 0 ≤ β) (x : Site) :
    readings (plus β) (siteProbe x) = spontaneousMagnetization 1 β := by
  rw [stationary_siteProbe (plus_stationary hb) x,
    ← stationary_siteProbe (plus_stationary hb) 0]
  exact (plus_spec hb).2.2

theorem plus_length (hb : 0 ≤ β) : ‖magnetization (plus β)‖ = spontaneousMagnetization 1 β := by
  rw [norm_coordinate, ← stationary_siteProbe (plus_stationary hb) 0, plus_mean hb,
    abs_of_nonneg (spontaneousMagnetization_mem_Icc 1 β).1]

theorem plus_pure (hb : 0 ≤ β) : IsPureGibbsState β (plus β) :=
  pure_of_maximal_one hb (plus_stationary hb) (plus_gibbs hb) (plus_length hb)

theorem plus_ergodic (hb : 0 ≤ β) : IsErgodicGibbsState β (plus β) :=
  ergodic_of_pure (plus_stationary hb) (plus_pure hb)

theorem tendsto_plus (hb : 0 ≤ β) : Tendsto (Ising.plusLaw β) atTop (𝓝 (plus β)) := by
  apply tendsto_nhds_of_unique_mapClusterPt
  intro μ hμ
  have hg : IsGibbsState β μ := gibbs_of_volume_cluster (β := β)
    (b := fun _ _ => (spinEquiv true).val) (σ := fun _ _ => spinEquiv true)
    tendsto_const_nhds eventually_subset_box hμ
  refine maximal_unique hb hg (plus_gibbs hb) ?_ (plus_mean hb)
  intro x
  refine le_antisymm ((le_abs_self _).trans (abs_reading_le_spontaneous hb hg x)) ?_
  rw [← plus_mean hb x]
  apply (isClosed_le continuous_const
    (ProbabilityMeasure.continuous_integral_continuousMap (siteProbe x))).mem_of_mapClusterPt hμ
  filter_upwards [eventually_subset_box {x}] with r hr
  have hx := hr (Finset.mem_singleton_self x)
  change readings (plus β) (siteProbe x) ≤ ∫ σ, siteProbe x σ ∂(plusLaw β r).toMeasure
  rw [plusLaw_integral β hx]
  exact (le_abs_self _).trans (abs_integral_siteProbe_le_plus hb (plus_gibbs hb) hx)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar
end
