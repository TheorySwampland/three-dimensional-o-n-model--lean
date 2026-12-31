module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.State
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Tree.Dilate

/-! The marked state is covariant at each long step, including after a reordering of the family. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book

open Speed.Depth.Radial.Magnetic.Word
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open scoped Classical

variable {κ J : Type} [CommRing J] [Algebra ℝ J]
    (b : Book κ) (L : Space J →ₗ[J] J)

variable [Fintype κ] (D : Module.End J (κ → J)) (F : Frame κ)

open Letter.Period.Magnetic.Short (lens)
open Slot (shrinkBy)

variable {F L} {r : J} {v w : Family}

theorem transported (h : Fit F) (hd : Dilates (moment L) F.ratio r)
    (hv : Legal F.protect F.ratio.val v.2)
    (hw : Legal F.protect F.ratio.val w.2)
    (n : ℕ) (he : Tree.nodes (shrinkBy (lens F.ratio n) v) = Tree.nodes w) :
    move J (lens F.ratio n) (b.state L D F v) = b.state L D F w := by
  let a := lens F.ratio n
  have hm := (b.evaluates L D h hv).dilate a (move J a).toMonoidHom
    (b.move_rule L a D (hd.move n) F.ratio)
  rw [he] at hm
  exact hm.unique (b.evaluates L D h hw) h.one F.ratio_ge

theorem shrink (h : Fit F) (hd : Dilates (moment L) F.ratio r)
    (hw : Legal F.protect F.ratio.val w.2) (n : ℕ) :
    b.state L D F (shrinkBy (lens F.ratio n) w) = (radial J F.ratio^n) (b.state L D F w) := by
  rw [radial_move]
  exact (b.transported D h hd hw ((legal_scale _ _).mpr hw) n rfl).symm

theorem common (h : Fit F) (hd : Dilates (moment L) F.ratio r)
    (hv : Legal F.protect F.ratio.val v.2)
    (hw : Legal F.protect F.ratio.val w.2)
    (n : ℕ) (he : Tree.nodes (shrinkBy (lens F.ratio n) v) = Tree.nodes w) :
    L (b.state L D F v) = L (b.state L D F w) :=
  (hd.move n _).symm.trans (congrArg L (b.transported D h hd hv hw n he))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book
end
