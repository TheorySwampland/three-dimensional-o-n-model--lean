module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.LowTemperature
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.Monotone

/-! The boundary of the ordered set, continuity/boundary.md, lines 3–18
and 27–37. The argument applies even if the ordered set is disconnected. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold

def ordered (N : ℕ+) : Set ℝ :=
  {β : ℝ | 0 < β ∧ 0 < spontaneousMagnetization N β}

private theorem ordered_subset (N : ℕ+) : ordered N ⊆ Set.Ici (criticalBeta N) :=
  fun _ h => criticalBeta_le_of_pos h.1 h.2

theorem critical_mem_frontier (N : ℕ+) : criticalBeta N ∈ frontier (ordered N) := by
  constructor
  · rw [criticalBeta_eq_sInf]
    exact csInf_mem_closure (exists_ordered N) ⟨0, fun _ h => h.1.le⟩
  · intro hi
    have h := interior_mono (ordered_subset N) hi
    rw [interior_Ici] at h
    exact lt_irrefl _ h

variable {N : ℕ+}

theorem frontier_zero (hc : ContinuousOn (spontaneousMagnetization N) (Set.Ioi 0))
    {β : ℝ} (hb : 0 < β) (h : β ∈ frontier (ordered N)) :
    spontaneousMagnetization N β = 0 := by
  refine le_antisymm (le_of_not_gt fun hm => h.2 ?_) (spontaneousMagnetization_mem_Icc N β).1
  have ht := hc.continuousAt (Ioi_mem_nhds hb)
  exact mem_interior_iff_mem_nhds.mpr
    (Filter.inter_mem (Ioi_mem_nhds hb) (ht.preimage_mem_nhds (Ioi_mem_nhds hm)))

theorem positive_of_mem_closure {β : ℝ} (h : β ∈ closure (ordered N)) : 0 < β :=
  (criticalBeta_pos N).trans_le (closure_minimal (ordered_subset N) isClosed_Ici h)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold
end
