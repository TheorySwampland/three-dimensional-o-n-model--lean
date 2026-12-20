module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Probability
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! The factorial moment of order `k` dominates the atom at `k` after division
by the factorials. This gives a summable bound independent of the volume,
so no mass escapes when we pass to the limit on a finite set of arrows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace XY

open scoped ComplexConjugate

namespace Current

variable {B : Type} [Fintype B] {β : ℝ} {Λ : Finset Site}

theorem volume_probability_le (c : Colour) (hβ : 0 ≤ β) (j : B ↪ LatticeArrow)
    (h : sites j ⊆ Λ) (k : B → ℕ) :
    (volume c hβ Λ).toMeasure.real (observation j k) ≤ weight (fun _ => β/2) k := by
  have hk : 0 ≤ inverseKernel k 0 := by
    apply Finset.prod_nonneg
    intro i _
    simp only [Pi.zero_apply,inverseFactor,pow_zero]
    positivity
  have he : inverseKernel k 0 * falling k k = 1 := by
    rw [inverseKernel,falling,← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro i _
    simpa using inverseFactor_apply (k i) (k i) 0
  have hb := inverse_bound c hβ j h k 0
  rw [abs_of_nonneg hk,add_zero,weight_zero,mul_one,← integral_const_mul] at hb
  have hm := measurable_observation j k
  rw [← integral_indicator_one hm]
  refine le_trans (integral_mono ((integrable_const (1 : ℝ)).indicator hm)
    ((volume_falling c hβ j h k).1.const_mul _) ?_) hb
  intro m
  by_cases hm' : m ∈ observation j k
  · change _ ≤ inverseKernel k 0 * falling (sample j m) k
    rw [Set.indicator_of_mem hm',show sample j m = k from hm',he]
    exact le_rfl
  · rw [Set.indicator_of_notMem hm']
    exact mul_nonneg hk (falling_nonneg _ _)

theorem localMass_nonneg (c : Colour) (hβ : 0 ≤ β) (j : B ↪ LatticeArrow) (k : B → ℕ) :
    0 ≤ localMass c β j k :=
  ge_of_tendsto (tendsto_probability c hβ j k (Ω := id) (fun S => eventually_ge_atTop S))
    (Eventually.of_forall fun _ => measureReal_nonneg)

theorem localMass_le (c : Colour) (hβ : 0 ≤ β) (j : B ↪ LatticeArrow) (k : B → ℕ) :
    localMass c β j k ≤ weight (fun _ => β/2) k :=
  le_of_tendsto (tendsto_probability c hβ j k (Ω := id) (fun S => eventually_ge_atTop S))
    ((eventually_ge_atTop (sites j)).mono fun _ h => volume_probability_le c hβ j h k)

theorem real_eq_tsum {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X]
    (μ : Measure X) [IsFiniteMeasure μ] (s : Set X) :
    μ.real s = ∑' k, s.indicator (fun x => μ.real {x}) k := by
  have hs := (Set.to_countable s).measurableSet
  have hi : Integrable (s.indicator (1 : X → ℝ)) μ := (integrable_const _).indicator hs
  rw [← integral_indicator_one hs,integral_countable hi]
  apply tsum_congr
  intro k
  by_cases hk : k ∈ s <;> simp [hk]

theorem real_sample_eq_tsum (μ : ProbabilityMeasure Counts) (j : B ↪ LatticeArrow)
    (s : Set (B → ℕ)) :
    μ.toMeasure.real (sample j ⁻¹' s) =
      ∑' k, s.indicator (fun x => μ.toMeasure.real (observation j x)) k := by
  have hs := (Set.to_countable s).measurableSet
  have he := real_eq_tsum (μ.toMeasure.map (sample j)) s
  simp only [measureReal_def,Measure.map_apply (measurable_sample j) hs,
    Measure.map_apply (measurable_sample j) (measurableSet_singleton _)] at he
  exact he

theorem tendsto_window_sum (c : Colour) (hβ : 0 ≤ β) (j : B ↪ LatticeArrow)
    (s : Set (B → ℕ)) {ι : Type*} {l : Filter ι} {Ω : ι → Finset Site}
    (hΩ : ∀ S : Finset Site, ∀ᶠ i in l, S ⊆ Ω i) :
    Tendsto (fun i => (volume c hβ (Ω i)).toMeasure.real (sample j ⁻¹' s)) l
      (𝓝 (∑' k, s.indicator (localMass c β j) k)) := by
  simp only [real_sample_eq_tsum]
  apply tendsto_tsum_of_dominated_convergence (summable_weight (fun _ : B => β/2))
  · intro k
    by_cases hk : k ∈ s
    · simp only [Set.indicator_of_mem hk]
      exact tendsto_probability c hβ j k hΩ
    · simp only [Set.indicator_of_notMem hk]
      exact tendsto_const_nhds
  filter_upwards [hΩ (sites j)] with i hi k
  by_cases hk : k ∈ s
  · rw [Set.indicator_of_mem hk,Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
    exact volume_probability_le c hβ j hi k
  · rw [Set.indicator_of_notMem hk,norm_zero]
    exact weight_nonneg (fun _ => div_nonneg hβ zero_le_two) k

theorem hasSum_localMass (c : Colour) (hβ : 0 ≤ β) (j : B ↪ LatticeArrow) :
    HasSum (localMass c β j) 1 := by
  have ht := tendsto_window_sum c hβ j Set.univ (Ω := id) (fun S => eventually_ge_atTop S)
  simp only [Set.preimage_univ,measureReal_def,measure_univ,ENNReal.toReal_one,
    Set.indicator_univ] at ht
  have hs := Summable.of_nonneg_of_le (localMass_nonneg c hβ j) (localMass_le c hβ j)
    (summable_weight _)
  exact (tendsto_nhds_unique ht tendsto_const_nhds) ▸ hs.hasSum

def windowPMF (c : Colour) (hβ : 0 ≤ β) (j : B ↪ LatticeArrow) : PMF (B → ℕ) :=
  ⟨fun k => ENNReal.ofReal (localMass c β j k),by
    have hs := hasSum_localMass c hβ j
    have he : ∑' k, ENNReal.ofReal (localMass c β j k) = 1 := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (localMass_nonneg c hβ j) hs.summable,
        hs.tsum_eq,ENNReal.ofReal_one]
    exact he ▸ CompleteLattice.summable.hasSum⟩

def windowLaw (c : Colour) (hβ : 0 ≤ β) (j : B ↪ LatticeArrow) :
    ProbabilityMeasure (B → ℕ) := ⟨(windowPMF c hβ j).toMeasure,inferInstance⟩

theorem windowLaw_singleton (c : Colour) (hβ : 0 ≤ β) (j : B ↪ LatticeArrow) (k : B → ℕ) :
    (windowLaw c hβ j).toMeasure.real {k} = localMass c β j k := by
  rw [measureReal_def,show (windowLaw c hβ j).toMeasure {k} =
    ENNReal.ofReal (localMass c β j k) from
    (windowPMF c hβ j).toMeasure_apply_singleton k (measurableSet_singleton k),
    ENNReal.toReal_ofReal (localMass_nonneg c hβ j k)]

theorem tendsto_windowLaw (c : Colour) (hβ : 0 ≤ β) (j : B ↪ LatticeArrow)
    (s : Set (B → ℕ)) {ι : Type*} {l : Filter ι} {Ω : ι → Finset Site}
    (hΩ : ∀ S : Finset Site, ∀ᶠ i in l, S ⊆ Ω i) :
    Tendsto (fun i => (volume c hβ (Ω i)).toMeasure.real (sample j ⁻¹' s)) l
      (𝓝 ((windowLaw c hβ j).toMeasure.real s)) := by
  rw [real_eq_tsum _ s,funext (windowLaw_singleton c hβ j)]
  exact tendsto_window_sum c hβ j s hΩ

end Current

end XY

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
