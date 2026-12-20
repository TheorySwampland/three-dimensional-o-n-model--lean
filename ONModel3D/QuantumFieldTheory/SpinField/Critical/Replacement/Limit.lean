module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement.Law

/-! The positive-boundary sign law for each fixed environment.
Increasing cylinder tests determine the full law by Lipschitz adjustment,
so the limit is independent of the finite exhaustion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Sign
open scoped Topology InnerProductSpace NNReal

variable {N : ℕ+} {β : ℝ} {μ ν : ProbabilityMeasure (SpinConfiguration N)}
  {Λ Ω S : Finset Site} {u : Spin N} {σ τ : SpinConfiguration N}

theorem cluster_reading (hβ : 0 ≤ β)
    (h : MapClusterPt ν atTop (fun Λ => plusLaw u β Λ σ))
    {F : C(SpinConfiguration N,ℝ)} (hf : Upward u F) :
    readings ν F = ⨅ Λ, plus u β Λ F σ := by
  have hb : BddBelow (Set.range fun Λ => plus u β Λ F σ) := by
    refine ⟨-‖F‖,?_⟩
    rintro _ ⟨Λ,rfl⟩
    exact (abs_le.mp (abs_update_le u β Λ (positive u σ) F)).1
  have ht := tendsto_atTop_ciInf (hf.antitone hβ σ) hb
  obtain ⟨U,hU,hc⟩ := mapClusterPt_iff_ultrafilter.mp h
  have he := ((ProbabilityMeasure.continuous_integral_continuousMap F).tendsto ν).comp hc
  simp only [Function.comp_def,integral_plusLaw _ _ _ _ F.continuous] at he
  exact tendsto_nhds_unique he (ht.mono_left hU)

theorem unique_cluster (hβ : 0 ≤ β)
    (hμ : MapClusterPt μ atTop (fun Λ => plusLaw u β Λ σ))
    (hν : MapClusterPt ν atTop (fun Λ => plusLaw u β Λ σ)) : μ = ν := by
  apply Sign.ext_of_lipschitz
  intro S F L hf
  have he (G : C(SpinConfiguration N,ℝ)) (hg : Upward u G) : readings μ G = readings ν G :=
    (cluster_reading hβ hμ hg).trans (cluster_reading hβ hν hg).symm
  have h := he _ (upward_observe (increasing_adjusted u hf))
  rw [readings_adjusted,readings_adjusted,he _ (upward_height u S)] at h
  exact add_left_cancel h

def limitLaw (u : Spin N) (β : ℝ) (σ : SpinConfiguration N) :
    ProbabilityMeasure (SpinConfiguration N) :=
  letI : Nonempty (ProbabilityMeasure (SpinConfiguration N)) := ⟨plusLaw u β ∅ σ⟩
  limUnder atTop (fun Λ => plusLaw u β Λ σ)

theorem tendsto_plusLaw (u : Spin N) (hβ : 0 ≤ β) (σ : SpinConfiguration N) :
    Tendsto (fun Λ => plusLaw u β Λ σ) atTop (𝓝 (limitLaw u β σ)) := by
  obtain ⟨ν,_,hν⟩ := isCompact_univ.exists_mapClusterPt
    (u := fun Λ => plusLaw u β Λ σ) (f := atTop) (by simp)
  apply tendsto_nhds_limUnder
  exact ⟨ν,tendsto_nhds_of_unique_mapClusterPt (fun _ hμ => unique_cluster hβ hμ hν)⟩

theorem tendsto_plus (u : Spin N) (hβ : 0 ≤ β) (σ : SpinConfiguration N)
    {F : SpinConfiguration N → ℝ} (hf : Continuous F) :
    Tendsto (fun Λ => plus u β Λ F σ) atTop (𝓝 (∫ τ, F τ ∂(limitLaw u β σ).toMeasure)) := by
  let G : C(SpinConfiguration N,ℝ) := ⟨F,hf⟩
  have he := ((ProbabilityMeasure.continuous_integral_continuousMap G).tendsto _).comp
    (tendsto_plusLaw u hβ σ)
  exact he.congr' (Eventually.of_forall fun Λ => integral_plusLaw u β Λ σ hf)

theorem limitLaw_positive (u : Spin N) (β : ℝ) (σ : SpinConfiguration N) :
    limitLaw u β (positive u σ) = limitLaw u β σ := by
  simp only [limitLaw,plusLaw,positive_idem]

theorem limitLaw_projection (he : projection u σ = projection u τ) (β : ℝ) :
    limitLaw u β σ = limitLaw u β τ := by
  rw [← limitLaw_positive u β σ,← limitLaw_positive u β τ,positive_of_projection he]

theorem integral_update_limit (u : Spin N) (hβ : 0 ≤ β) (σ : SpinConfiguration N)
    (Λ : Finset Site) {F : SpinConfiguration N → ℝ} (hf : Continuous F) :
    (∫ τ, update u β Λ F τ ∂(limitLaw u β σ).toMeasure) =
      ∫ τ, F τ ∂(limitLaw u β σ).toMeasure := by
  apply tendsto_nhds_unique_of_eventuallyEq (tendsto_plus u hβ σ (continuous_update u β Λ hf))
    (tendsto_plus u hβ σ hf)
  filter_upwards [eventually_ge_atTop Λ] with Ω h
  exact plus_consistent h u β F σ

theorem integral_positive (u : Spin N) (hβ : 0 ≤ β) (σ : SpinConfiguration N)
    {F : SpinConfiguration N → ℝ} (hf : Continuous F) :
    (∫ τ, F (positive u τ) ∂(limitLaw u β σ).toMeasure) = F (positive u σ) := by
  have he := tendsto_plus u hβ σ (hf.comp (continuous_positive u))
  apply tendsto_nhds_unique he
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun Λ => ?_)
  simp only [plus,update,Function.comp_apply,positive_assign,positive_idem,
    ← Finset.mul_sum,sum_chance,mul_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement
end
