module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Boundary
import ONModel3D.StatisticalMechanics.FixedCenter.Result

/-! Common free and periodic limits for two to four spin components.
See continuity/endpoint.md, line 26, continuity/boundary.md, lines 35–37,
and os/vector/endpoint.md, lines 164–172. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold

open Filter MeasureTheory
open scoped Topology

variable {N : ℕ+}

theorem free_le_star (hN : 2 ≤ N.val) (hn : N.val ≤ 4) {β : ℝ} (hb : 0 < β)
    (hl : β ≤ betaStar N) : IsFreeBoundaryState β (isotropicState N β) :=
  FixedCenter.free_of_le_critical_of_le_four hn hb (hl.trans (betaStar_le_critical hN))

theorem free_frontier (hN : 2 ≤ N.val) (hn : N.val ≤ 4) {β : ℝ}
    (h : β ∈ frontier (ordered N)) : IsFreeBoundaryState β (isotropicState N β) :=
  FixedCenter.free_of_zero_of_le_four hn (positive_of_mem_closure h.1) (frontier_phase hN h).1

theorem tendsto_free_star (hN : 2 ≤ N.val) (hn : N.val ≤ 4)
    {ι : Type*} {l : Filter ι} {t : ι → ℝ} {ν : ι → ProbabilityMeasure (SpinConfiguration N)}
    (ht : Tendsto t l (𝓝 (betaStar N))) (hl : ∀ᶠ i in l, t i ≤ betaStar N)
    (hf : ∀ᶠ i in l, IsFreeBoundaryState (t i) (ν i)) :
    Tendsto ν l (𝓝 (isotropicState N (betaStar N))) := by
  have hu := uniqueIsotropic_of_two_le hN (betaStar_pos hN)
  refine (hu.continuousAt.tendsto.comp ht).congr' ?_
  filter_upwards [ht.eventually_const_lt (betaStar_pos hN), hl, hf] with i hi hle hfree
  exact free_unique (free_le_star hN hn hi hle) hfree

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold
end
