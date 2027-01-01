module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Remote.Join

/-! Recombine the two pieces after deletion, or put the same local diagram on exactly one capped side. The equalities are between actual node sets and do not require a choice of ordering. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route.Remote

open Finset Network Network.Flow
open Network.Flow.Mark.Tree (Clear Surround nodes mem_nodes nodes_join)
open Network.Flow.Room (Ratio Fragment triangle of_fit)
open Network.Flow.Mark (Book)
open QFTInfra.Foundation (Point radius)
open scoped Classical

variable {κ : Type} {F : Frame κ} {O Y : Flow.Family} {u : ℝ}
    {g : Flow.Sphere} {n : ℕ} {a : Fin O.1}


variable (hc : Room.Cut F.protect F.ratio.val O g n a) (ho : Mark.Book.Remote F O) (hf : Fit F) (hu : u < 1/2)
    (hy : Slot.ValidLocal F u Y)

include hc ho hf hu hy

theorem dropped_nodes :
    nodes (unmark F.ratio.val F.ratio.property g (join O Y)) =
      nodes (join (unmark F.ratio.val F.ratio.property g O) Y) := by
  rw [unmark,nodes_join,nodes_join,unmark,nodes_join,
    inner_nodes hc ho hf hu hy,outer_nodes hc ho hf hu hy]
  cases hit 0 g <;> simp only [ite_true,Bool.false_eq_true,ite_false,union_empty]
  · rw [union_assoc]
  rw [union_right_comm]

theorem inner_cap (v : Flow.Family) :
    nodes (join (innerPart F.ratio.val g (join O Y)) v) =
      if hit 0 g then nodes (join (join (innerPart F.ratio.val g O) v) Y)
      else nodes (join (innerPart F.ratio.val g O) v) := by
  rw [nodes_join,inner_nodes hc ho hf hu hy]
  cases hit 0 g <;> simp only [nodes_join,ite_true,Bool.false_eq_true,ite_false,union_empty]
  rw [union_right_comm]

theorem outer_cap (v : Flow.Family) :
    nodes (join (outerPart F.ratio.val F.ratio.property g (join O Y)) v) =
      if hit 0 g then nodes (join (outerPart F.ratio.val F.ratio.property g O) v)
      else nodes (join (join (outerPart F.ratio.val F.ratio.property g O) v) Y) := by
  rw [nodes_join,outer_nodes hc ho hf hu hy]
  cases hit 0 g <;> simp only [nodes_join,ite_true,Bool.false_eq_true,ite_false,union_empty]
  rw [union_right_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route.Remote
end
