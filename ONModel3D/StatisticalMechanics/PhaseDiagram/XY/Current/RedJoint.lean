module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.RedWindow
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! Convergence of the two-window red law on every event in the
countable product of the two count spaces. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace XY
namespace Current

variable {β : ℝ} {B D : Type} [Fintype B] [Fintype D]

def pairSample (j : B ↪ LatticeArrow) (k : D ↪ LatticeArrow) (a : Site)
    (m : Counts) : (B → ℕ) × (D → ℕ) := (sample j m,sample k (shiftCounts a m))

omit [Fintype B] [Fintype D] in
theorem measurable_pairSample (j : B ↪ LatticeArrow) (k : D ↪ LatticeArrow) (a : Site) :
    Measurable (pairSample j k a) :=
  (measurable_sample j).prodMk ((measurable_sample k).comp (measurable_shiftCounts a))

omit [Fintype B] [Fintype D] in
theorem pairSample_singleton (j : B ↪ LatticeArrow) (k : D ↪ LatticeArrow) (a : Site)
    (z : (B → ℕ) × (D → ℕ)) :
    pairSample j k a ⁻¹' {z} = observation j z.1 ∩ (shiftCounts a ⁻¹' observation k z.2) := by
  rcases z with ⟨r,s⟩
  ext m
  change (sample j m,sample k (shiftCounts a m)) = (r,s) ↔
    sample j m = r ∧ sample k (shiftCounts a m) = s
  rw [Prod.mk.injEq]

theorem red_joint_mixing (hβ : 0 ≤ β) (j : B ↪ LatticeArrow) (k : D ↪ LatticeArrow)
    (U : Set ((B → ℕ) × (D → ℕ))) :
    Tendsto (fun a => (limitLaw .red hβ).toMeasure.real (pairSample j k a ⁻¹' U))
      cofinite (𝓝 (((windowLaw .red hβ j).toMeasure.prod
        (windowLaw .red hβ k).toMeasure).real U)) := by
  have hu := (Set.to_countable U).measurableSet
  let μ := (limitLaw .red hβ).toMeasure
  let ν := (windowLaw .red hβ j).toMeasure.prod (windowLaw .red hβ k).toMeasure
  have he (a : Site) : μ.real (pairSample j k a ⁻¹' U) =
      ∑' z, U.indicator (fun v => μ.real
        (observation j v.1 ∩ (shiftCounts a ⁻¹' observation k v.2))) z := by
    rw [← map_measureReal_apply (measurable_pairSample j k a) hu,real_eq_tsum]
    simp only [map_measureReal_apply (measurable_pairSample j k a) (measurableSet_singleton _),
      pairSample_singleton]
  have hv (z : (B → ℕ) × (D → ℕ)) :
      ν.real {z} = localMass .red β j z.1 * localMass .red β k z.2 := by
    rcases z with ⟨r,s⟩
    rw [← Set.singleton_prod_singleton,measureReal_prod_prod,windowLaw_singleton,
      windowLaw_singleton]
  let A : B → ℝ := fun _ => β/2
  let C : D → ℝ := fun _ => β/2
  have ha : 0 ≤ weight A := weight_nonneg (fun _ => div_nonneg hβ zero_le_two)
  have hc : 0 ≤ weight C := weight_nonneg (fun _ => div_nonneg hβ zero_le_two)
  change Tendsto (fun a => μ.real (pairSample j k a ⁻¹' U)) cofinite (𝓝 (ν.real U))
  rw [real_eq_tsum ν U]
  simp only [he,hv]
  apply tendsto_tsum_of_dominated_convergence
    ((summable_weight A).mul_of_nonneg (summable_weight C) ha hc)
  · intro z
    by_cases hz : z ∈ U
    · simp only [Set.indicator_of_mem hz]
      exact red_atom_mixing hβ j k z.1 z.2
    · simp only [Set.indicator_of_notMem hz]
      exact tendsto_const_nhds
  filter_upwards [eventually_red_atom_le hβ j k] with a h z
  by_cases hz : z ∈ U
  · rw [Set.indicator_of_mem hz,Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
    exact h z.1 z.2
  · rw [Set.indicator_of_notMem hz,norm_zero]
    exact mul_nonneg (ha _) (hc _)

theorem red_window_mixing (hβ : 0 ≤ β) (j : B ↪ LatticeArrow) (k : D ↪ LatticeArrow)
    (U : Set (B → ℕ)) (V : Set (D → ℕ)) :
    Tendsto (fun a => (limitLaw .red hβ).toMeasure.real
      ((sample j ⁻¹' U) ∩ (shiftCounts a ⁻¹' (sample k ⁻¹' V)))) cofinite
      (𝓝 ((limitLaw .red hβ).toMeasure.real (sample j ⁻¹' U) *
        (limitLaw .red hβ).toMeasure.real (sample k ⁻¹' V))) := by
  have h := red_joint_mixing hβ j k (U ×ˢ V)
  rw [measureReal_prod_prod,← limitLaw_sample .red hβ j,← limitLaw_sample .red hβ k,
    map_measureReal_apply (measurable_sample j) (Set.to_countable U).measurableSet,
    map_measureReal_apply (measurable_sample k) (Set.to_countable V).measurableSet] at h
  exact h

end Current
end XY

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
