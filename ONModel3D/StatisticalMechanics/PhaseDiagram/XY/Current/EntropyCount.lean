module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.EntropyBoundary

/-! Numbered copies meeting the boundary layer. A bond with both
endpoints in the layer is counted once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

variable {Λ U : Finset Site}

def boundaryCopies (z : Region Λ U) : ℕ :=
  ∑ e : ↥(boundaryBonds Λ U), (z.1 e.val).1

theorem boundaryCopies_congr {z v : Region Λ U} (h : ∀ e, (z.1 e).1 = (v.1 e).1) :
    boundaryCopies z = boundaryCopies v :=
  Finset.sum_congr rfl fun e _ => h e.val

theorem card_boundaryCopies (z : Region Λ U) :
    Fintype.card (Σ e : ↥(boundaryBonds Λ U), Fin (z.1 e.val).1) = boundaryCopies z := by
  simp only [Fintype.card_sigma,Fintype.card_fin,boundaryCopies]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end
