module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.High
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Exhaustion
import ONModel3D.StatisticalMechanics.PhaseDiagram.ZeroRadius
import ONModel3D.StatisticalMechanics.PhaseDiagram.IsotropicLimit

/-! Summability at zero inverse temperature, including the endpoint in
the convention of infrared/scale.md, lines 5–18. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold

open Filter MeasureTheory QuantumFieldTheory.SpinField
open scoped Topology

theorem summable_zero {N : ℕ+} {μ : ProbabilityMeasure (SpinConfiguration N)}
    (hg : IsGibbsState 0 μ) : Summable (spinTwoPoint μ) := by
  have hu : UniqueIsotropic N 0 :=
    fun _ h _ h' => gibbs_unique_zero N h.2.1 h'.2.1
  obtain ⟨a, ha⟩ := exists_sides
  have ht : Tendsto (fun i => torusState N 0 (project (a i))) atTop (𝓝 μ) := by
    rw [show μ = isotropicState N 0 from gibbs_unique_zero N hg (isotropicState_spec N 0).2.1]
    exact hu.tendsto_torus (t := fun _ => 0) (p := fun i => project (a i))
      tendsto_const_nhds (eventually_injective ha)
  have hp := Critical.positive_of_tendsto ht
    (Eventually.of_forall fun i => Critical.positive_torus N le_rfl (project (a i)))
  by_contra hs
  obtain ⟨r, hr⟩ := ((local_unbounded hp.twoPoint_nonneg hs).eventually_gt_atTop 1).exists
  apply hr.not_ge
  refine le_of_tendsto (((continuous_local N r).tendsto μ).comp ht) ?_
  filter_upwards [eventually_injective ha (box r)] with i hi
  exact (local_le N le_rfl (a i) hi).trans (chi_zero N (a i))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold
end
