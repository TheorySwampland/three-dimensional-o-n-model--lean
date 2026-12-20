module

public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.OrderClosed

/-! Closed zero-limit constraints in continuity/marginal.md, lines 45–59.
At a fixed first scale the second scale tends to infinity on each
zero-limit point. The resulting closed bound persists on the closure. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched

open Filter
open scoped Topology

theorem isClosed_zero_limit {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsClosed S)
    {F : ℕ → X → ℝ} (hc : ∀ n, Continuous (F n))
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ a in atTop, ∀ᶠ r in atTop, ∀ x ∈ S, |F a x - F r x| ≤ ε) :
    IsClosed {x | x ∈ S ∧ Tendsto (fun n => F n x) atTop (𝓝 0)} := by
  let Z := {x | x ∈ S ∧ Tendsto (fun n => F n x) atTop (𝓝 0)}
  apply isClosed_of_closure_subset
  intro x hx
  refine ⟨closure_minimal (s := Z) (fun _ hy => hy.1) hS hx, ?_⟩
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,hle⟩ := exists_between hε
  filter_upwards [hu δ hδ] with a ha
  have hz : Z ⊆ {y | |F a y| ≤ δ} := by
    intro y hy
    have ht := ((tendsto_const_nhds (x := F a y)).sub hy.2).abs
    rw [sub_zero] at ht
    exact le_of_tendsto ht (ha.mono fun _ hr => hr y hy.1)
  rw [Real.dist_eq, sub_zero]
  exact lt_of_le_of_lt (closure_minimal hz (isClosed_le (hc a).abs continuous_const) hx) hle

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched
