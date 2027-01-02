module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Dynamic.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.State

/-! The open state of a legal family satisfies the tree rule for the spatially varying matrix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Dynamic

open Network Network.Flow Network.Flow.Mark
open Critical (Spacing)
open Flow.Mark.Book (sphere)
open scoped Classical

variable {κ J : Type} [CommRing J] [Algebra ℝ J]
    (b : Book κ) (L : Space J →ₗ[J] J)
    (G : Sphere → Matrix κ κ J) (B : Spacing)
    {s : Diagram.Shape} (x : Diagram.Data s)

variable [Fintype κ] (F : Frame κ)

def state (w : Flow.Family) :=
  Source.value L (token J ∘ b.labels F.ratio (Flow.Mark.Tree.data w))
    (gate G F.ratio (Flow.Mark.Tree.data w)) (b.code F w)

variable {F} {w : Flow.Family}

theorem evaluates (h : Fit F) (hw : Legal F.protect F.ratio.val w.2) :
    Flow.Mark.Tree.Evaluates F.protect F.ratio.val (rule b L G F.ratio)
      (Flow.Mark.Tree.nodes w) (state b L G F w) :=
  (compatible b L G F.ratio (Flow.Mark.Tree.data w)).evaluates
    (one_lt_two.trans_le (Book.bound h)) F.ratio_ge h.ratio hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Dynamic
end
