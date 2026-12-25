module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Passage
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Swap.Result

/-! The exchange of labels between two tables of a boundary state with any
number of components, large-charge/labelexchange.md, (1), (4) and (5). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product

open Filter MeasureTheory
open scoped Topology
open Threshold (BoundaryState)

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The tables of sites of the dyadic tori converge to the tables of the state. -/
theorem site_passage (h : BoundaryState β ν) (i j : Fin N) (P M : Multiset Site) :
    Tendsto (fun k => Swap.siteTable Prod.fst (torusTarget (dyadicProjection k)) (fun _ => β) i j
      (P.map (dyadicProjection k)) (M.map (dyadicProjection k))) atTop
      (𝓝 (Growth.table i j ν P M)) := by
  simpa only [Swap.siteTable, Multiset.map_map] using! table_passage h i j P M

/-- All exchanges of labels of a boundary state. -/
theorem exchange (hij : i ≠ j) (h : BoundaryState β ν) : Growth.Exchange i j ν where
  cross P M a b c d := (cross hij h P M a b c d).1
  uncross P M a b c d := (cross hij h P M a b c d).2
  slide P M a b c d := slide hij h P M a b c d
  multiple n := by
    have hm : Swap.Multiple (Growth.table i j ν) := Swap.Multiple.limit
      (Eventually.of_forall fun k => Swap.graph_multiple (u := Prod.fst)
        (v := torusTarget (dyadicProjection k)) (J := fun _ => β) (dyadicProjection k) hij
        fun _ => h.pos.le) (site_passage h i j)
    exact ⟨_, fun D E P M P' M' x hx hn => hm n D E P M P' M' x hx hn⟩
  pair n := by
    have hp : Swap.Pair (Growth.table i j ν) := Swap.Pair.limit
      (Eventually.of_forall fun k => Swap.graph_pair (u := Prod.fst)
        (v := torusTarget (dyadicProjection k)) (J := fun _ => β) (dyadicProjection k) hij
        fun _ => h.pos.le) (site_passage h i j)
    exact ⟨_, fun P M x hn => hp n P M x hn⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product
end
