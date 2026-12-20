module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.BondReading
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import ONModel3D.StatisticalMechanics.Directional.Neighbor

/-! The unoriented graph of a set of open lattice bonds,
continuity/scalar-phase §3.3 and scalar-variance/finite.md. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar

variable {s t : Set LatticeBond} {e : LatticeBond} {x y : Site}

theorem symEdge_injective : Function.Injective (fun e : LatticeBond => s(e.1, target e)) := by
  intro e f h
  exact Directional.bond_unique (Sym2.eq_iff.mp h) (.inl ⟨rfl, rfl⟩)

def graph (s : Set LatticeBond) : SimpleGraph Site where
  Adj x y := ∃ e ∈ s, s(x,y) = s(e.1, target e)
  symm := ⟨by
    rintro x y ⟨e, he, h⟩
    exact ⟨e, he, Sym2.eq_swap.trans h⟩⟩
  loopless := ⟨by
    rintro x ⟨e, _, h⟩
    exact Directional.not_adjacent x
      (Directional.mem_adjacent_iff.mpr ⟨e, Sym2.eq_iff.mp h.symm⟩)⟩

theorem graph_adj : (graph s).Adj x y ↔
    ∃ e ∈ s, (x = e.1 ∧ y = target e) ∨ (y = e.1 ∧ x = target e) := by
  change (∃ e ∈ s, s(x,y) = s(e.1, target e)) ↔ _
  simp only [Sym2.eq_iff, and_comm (a := x = target _)]

theorem graph_mono (h : s ⊆ t) : graph s ≤ graph t := by
  rintro _ _ ⟨e, he, hxy⟩
  exact ⟨e, h he, hxy⟩

theorem graph_step {s : Set LatticeBond} ⦃x y : Site⦄ (h : (graph s).Adj x y) : dist x y ≤ 1 := by
  have hm (e : LatticeBond) : dist e.1 (target e) ≤ 1 := by
    rw [target, dist_comm, dist_eq_norm, add_sub_cancel_left]
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro k
    by_cases hk : k = e.2 <;> simp [hk]
  obtain ⟨e, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := graph_adj.mp h
  · exact hm e
  · rw [dist_comm]
    exact hm e

theorem graph_mem_iff : (graph s).Adj e.1 (target e) ↔ e ∈ s := by
  constructor
  · rintro ⟨f, hf, he⟩
    exact (symEdge_injective he).symm ▸ hf
  · exact fun he => ⟨e, he, rfl⟩

theorem graph_delete_set (s : Set LatticeBond) (F : Set (Sym2 Site)) :
    (graph s).deleteEdges F = graph {e ∈ s | s(e.1, target e) ∉ F} := by
  ext x y
  rw [SimpleGraph.deleteEdges_adj]
  constructor
  · rintro ⟨⟨e, he, hxy⟩, hn⟩
    exact ⟨e, ⟨he, hxy ▸ hn⟩, hxy⟩
  · rintro ⟨e, ⟨he, hn⟩, hxy⟩
    exact ⟨⟨e, he, hxy⟩, hxy.symm ▸ hn⟩

theorem graph_delete (s : Set LatticeBond) (e : LatticeBond) :
    (graph s).deleteEdges {s(e.1, target e)} = graph (s \ {e}) := by
  rw [graph_delete_set]
  apply congrArg graph
  ext f
  exact and_congr_right fun _ => not_congr symEdge_injective.eq_iff

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar
