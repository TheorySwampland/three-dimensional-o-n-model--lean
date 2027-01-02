module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Dynamic.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Order

/-! Open a bridge at its actual lower, upper and intermediate radii. The formulas include the length-zero Gram word and do not require dilation invariance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Dynamic

open Network Network.Flow Network.Flow.Mark Finset
open Critical (Spacing)
open Flow.Mark.Tree (nodes mem_nodes nodes_join nodes_scale within_scale)
open Flow.Slot (shrinkBy)
open scoped Classical

variable {κ J : Type} [CommRing J] [Algebra ℝ J] [Fintype κ]
    (b : Book κ) (L : Space J →ₗ[J] J) (G : Sphere → Matrix κ κ J)
    {F : Frame κ} {v w : Flow.Family} {q : Sphere} {n : ℕ}
open Flow.Mark.Book (motion)

theorem separate (h : Fit F) (a : Spacing) (hs : Scene F.protect F.ratio.val q n v w) :
    state b L G F (shrinkBy a (Flow.join (Flow.join (ring q n) v) w)) =
      word J (shrinkBy a v) *
        packet b L G F.ratio (motion a q) (word J (shrinkBy a w)) n := by
  have hi := shrunk a (clear h.one F.ratio_ge hs)
  have hv := evaluates b L G h (w := shrinkBy a (Flow.join (Flow.join (ring q n) v) w))
    ((legal_scale _ _).mpr hs.front)
  have he : nodes (shrinkBy a (Flow.join (Flow.join (ring q n) v) w)) =
      nodes (shrinkBy a v) ∪ nodes (shrinkBy a (Flow.join (ring q n) w)) := by
    simp only [scale_join,nodes_join]
    rw [Finset.union_comm (nodes (shrinkBy a (ring q n))),Finset.union_assoc]
  rw [he] at hv
  have hf := hi.graft h.one F.ratio_ge hv (chain b L G h a hs)
  exact hf.unique ((plain b L G h a hs.outside hs.left).clear
    (C := fun _ => False) (fun _ _ => id) _) h.one F.ratio_ge

theorem bottom (h : Fit F) (a : Spacing) (i j : Fin F.ends.count) :
    state b L G F (shrinkBy a (F.bridge i j 0)) =
      word J (shrinkBy a (F.topWord i Frame.unit.2)) * word J (shrinkBy a (F.lowWord j)) := by
  have hp := (F.topWord_plain i Frame.unit.2).join (F.lowWord_plain j)
  have hv := evaluates b L G h (w := shrinkBy a (F.bridge i j 0))
    ((legal_scale _ _).mpr (Book.legal_bridge h i j 0))
  rw [hv.unique (plain b L G h a hp (h.pair i j)) h.one F.ratio_ge,
    F.bridge_zero,scale_join,word_join]

theorem bridge (h : Fit F) (a : Spacing) (i j : Fin F.ends.count) (n : ℕ) :
    state b L G F (shrinkBy a (F.bridge i j (n+1))) =
      word J (shrinkBy a (F.topWord i (F.summit F.ratio n))) *
        packet b L G F.ratio (motion a (0,F.ratio)) (word J (shrinkBy a (F.lowWord j))) n := by
  rw [F.bridge_succ,separate b L G h a (h.ladder_scene i j n)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Dynamic
end
