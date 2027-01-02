module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Rule

/-! A wall consults the matrix at its own position and radius. All positions in a diagram use the same realization of the leg measurements. -/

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

def gate (v : Cut.Key s κ) : J :=
  G (sphere B (x.2 v.1) v.2.1) v.2.2.1 v.2.2.2

variable {a : Cut.Atom s → Space J}

theorem inside (ha : b.Fixed B x a) (g : Cut.Key s κ → J)
    (i : Diagram.Chain s) (j : ℕ) (k : κ) :
    Source.value L a g (((b.scheme s).wall i j).inside k) =
      b.front J (sphere B (x.2 i) j) k := by
  rw [Book.scheme,Cut.scheme]
  dsimp only
  rw [Source.combine,Book.front]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Source.word,b.place B x ha]
  rfl

theorem outside (ha : b.Fixed B x a) (g : Cut.Key s κ → J)
    (i : Diagram.Chain s) (j : ℕ) (k : κ) :
    Source.value L a g (((b.scheme s).wall i j).outside k) =
      b.rear J (sphere B (x.2 i) j) k := by
  rw [Book.scheme,Cut.scheme]
  dsimp only
  rw [Source.combine,Book.rear]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Source.word,b.place B x ha]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Dynamic
end
