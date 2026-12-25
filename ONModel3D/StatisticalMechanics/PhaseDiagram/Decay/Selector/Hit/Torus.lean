module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit.Vacuum
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Domination.Torus
import Mathlib.Tactic

/-! The coupling of a torus is the coupling matrix of its graph, so the paths of the graph
and the predictions on the torus read the same model, plateau/hit.md, (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] {β : ℝ} {p : Site →+ T}

/-- The two forms of the coupling of a torus. -/
theorem link_couple : Far.Domination.link β p = couple Prod.fst (torusTarget p) fun _ => β := by
  funext x z
  rw [couple, Far.Domination.link, Fintype.sum_prod_type]
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := (Finset.univ : Finset T)), Finset.sum_comm (s := (Finset.univ : Finset T))]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_
  · rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ x) fun t _ ht => by simp [ht]]
    simp [eq_comm]
  · rw [Finset.sum_eq_single_of_mem z (Finset.mem_univ z) fun t _ ht => by simp [ht]]
    simp [eq_comm]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit
end
