module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Susceptibility
import ONModel3D.StatisticalMechanics.Cylinder
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Fixed-box susceptibility of the full spin, including the origin.
See continuity/endpoint.md, lines 5–12 and 32, and continuity/boundary.md,
lines 27–29. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold

open Filter MeasureTheory QuantumFieldTheory.SpinField

theorem continuous_local (N : ℕ+) (R : ℕ) :
    Continuous (fun ν : ProbabilityMeasure (SpinConfiguration N) =>
      Critical.susceptibility ν R) :=
  Critical.continuous_susceptibility N R

theorem local_unbounded {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
    (hp : ∀ x, 0 ≤ spinTwoPoint ν x) (hs : ¬ Summable (spinTwoPoint ν)) :
    Tendsto (Critical.susceptibility ν) atTop atTop := by
  refine tendsto_atTop.mpr fun C => ?_
  have h : ∃ S : Finset Site, C < ∑ x ∈ S, spinTwoPoint ν x := by
    by_contra! h
    exact hs (summable_of_sum_le hp h)
  obtain ⟨S, hS⟩ := h
  filter_upwards [eventually_subset_box S] with R hR
  exact hS.le.trans (Finset.sum_le_sum_of_subset_of_nonneg hR fun x _ _ => hp x)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold
