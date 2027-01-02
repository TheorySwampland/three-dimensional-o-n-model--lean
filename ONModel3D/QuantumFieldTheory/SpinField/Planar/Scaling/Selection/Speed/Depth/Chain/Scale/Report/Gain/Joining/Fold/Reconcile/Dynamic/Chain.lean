module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Dynamic.Insert
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Dynamic.State
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Motion

/-! Treat the lower template and the marked chain as one inner family. Its value is the erasure packet of the lower word in the normalized drawing. -/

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

theorem plain (h : Fit F) (a : Spacing) (hp : Plain w)
    (hw : Legal F.protect F.ratio.val w.2) :
    Flow.Mark.Tree.Evaluates F.protect F.ratio.val (rule b L G F.ratio)
      (nodes (shrinkBy a w)) (word J (shrinkBy a w)) :=
  Flow.Mark.Tree.evaluates_plain h.one F.ratio_ge (plain_scale a hp)
    ((legal_scale _ _).mpr hw) (fun z => by rw [rule,mul_one])

theorem chain (h : Fit F) (a : Spacing) (hs : Scene F.protect F.ratio.val q n v w) :
    Flow.Mark.Tree.Evaluates F.protect F.ratio.val (rule b L G F.ratio)
      (nodes (shrinkBy a (Flow.join (ring q n) w)))
      (packet b L G F.ratio (motion a q) (word J (shrinkBy a w)) n) := by
  have hi := plain b L G h a hs.inside hs.right
  have hv := evaluates b L G h (w := shrinkBy a (Flow.join (ring q n) w))
    ((legal_scale _ _).mpr (Legal.join (legal_ring _ _ _ _) hs.right hs.to_ring))
  rw [scale_join,nodes_join,nodes_scale a (ring q n)] at hv ⊢
  cases n with
  | zero =>
    rw [Flow.Mark.Tree.nodes_ring_zero,image_empty,empty_union,packet]
    exact hi
  | succ n =>
    rw [Flow.Mark.Tree.nodes_ring_succ,image_singleton] at hv ⊢
    let i := Item.scale a (.inr (q.1,q.2,n))
    have he : ∀ z ∈ nodes (shrinkBy a w), Within F.protect F.ratio.val z i := by
      intro z hz
      rw [nodes_scale] at hz
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      obtain ⟨j,rfl⟩ := mem_nodes.mp hy
      exact (within_scale a _ _).mpr (hs.lower (Nat.succ_ne_zero n) j)
    have he' := Flow.Mark.Tree.wrapped h.one F.ratio_ge he hi hv
    rw [he'] at hv
    exact hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Dynamic
end
