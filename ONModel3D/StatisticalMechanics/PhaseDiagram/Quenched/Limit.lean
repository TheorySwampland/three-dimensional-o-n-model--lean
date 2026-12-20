module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.DefectBound
import Mathlib.Topology.Ultrafilter
import Mathlib.Tactic.FunProp

/-! Every limiting spin marginal with vanishing mark density obeys
the unperturbed Gibbs specification, continuity/quenched.md, line 80.
Each fixed test uses only eventual injectivity on one finite set. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Perturbation

open Filter MeasureTheory
open scoped Topology

variable {N : ℕ+} (P : Perturbation N) {β x : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {ι : Type*} {l : Filter ι} {s : ι → ℝ} {T : ι → Type}
  [∀ i, AddCommGroup (T i)] [∀ i, Fintype (T i)] {π : ∀ i, Site →+ T i}

theorem gibbs_of_state_tendsto [l.NeBot] (hs : ∀ i, Valid (s i) P.c)
    (ht : Tendsto s l (𝓝 0))
    (hp : ∀ S : Finset Site, ∀ᶠ i in l, Set.InjOn (π i) (S : Set Site))
    (hu : Tendsto (fun i => P.state β (π i) (hs i) x) l (𝓝 ν)) :
    IsTranslationInvariant ν ∧ IsGibbsState β ν := by
  refine ⟨(isClosed_translationInvariant N).mem_of_tendsto hu
    (Eventually.of_forall fun i => P.stationary_state β (π i) (hs i) x), ?_⟩
  rw [isGibbsState_iff]
  intro Λ S F
  obtain ⟨B, _, hlin, _⟩ := P.exists_bounds x
  let E (r : ℝ) := 2 * ‖F‖ * ((Real.exp (2 * (r * Λ.card * B)) - 1) +
    r * Λ.card * ∑ k, P.c k)
  have hc : Continuous E := by
    unfold E
    fun_prop
  have he : Tendsto (fun i => E (s i)) l (𝓝 0) := by
    simpa only [Function.comp_def, E, zero_mul, mul_zero, Real.exp_zero, sub_self, add_zero]
      using (hc.tendsto 0).comp ht
  have hleft := tendsto_iff_observe.mp hu S F
  have hright := ((ProbabilityMeasure.continuous_integral_continuousMap
    (⟨_, continuous_resample β Λ (observe F)⟩ : C(SpinConfiguration N, ℝ))).tendsto ν).comp hu
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  refine le_antisymm (le_of_tendsto_of_tendsto (hleft.sub hright).norm he ?_) (norm_nonneg _)
  filter_upwards [hp (neighborhood Λ ∪ S)] with i hi
  rw [Real.norm_eq_abs]
  exact P.abs_resample_state_le β (π i) Λ (hs i) hlin hi F

theorem gibbs_of_state_cluster (hs : ∀ i, Valid (s i) P.c) (ht : Tendsto s l (𝓝 0))
    (hp : ∀ S : Finset Site, ∀ᶠ i in l, Set.InjOn (π i) (S : Set Site))
    (hu : MapClusterPt ν l (fun i => P.state β (π i) (hs i) x)) :
    IsTranslationInvariant ν ∧ IsGibbsState β ν := by
  obtain ⟨U, hU, hu'⟩ := mapClusterPt_iff_ultrafilter.mp hu
  exact P.gibbs_of_state_tendsto hs (ht.mono_left hU) (fun S => (hp S).filter_mono hU) hu'

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Perturbation
