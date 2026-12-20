module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Visible
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.MarkLaw

/-! The event that every path between two anchors crosses a specified red bridge.
See scalar-phase §5.1 and §5.3. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar

def Across (e : LatticeBond) (x y : Site) : Set Net :=
  Red e ∩ {ω | (network ω).Reachable x y ∧ ¬ (broken e ω).Reachable x y}

theorem measurableSet_across (e : LatticeBond) (x y : Site) : MeasurableSet (Across e x y) :=
  (measurableSet_red e).inter ((measurableSet_reachable measurableSet_network_adj x y).inter
    (measurableSet_delete_reachable {s(e.1, target e)} x y).compl)

theorem across_shift (z : Site) (e : LatticeBond) (x y : Site) :
    shiftNet z ⁻¹' Across e x y = Across (moveEdge z e) (z+x) (z+y) := by
  rw [Across, Set.preimage_inter, red_shift, Across]
  congr 1
  ext ω
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, reachable_shift, broken,
    reachable_delete_shift, moveEdge_target]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar
