module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Dynamic.Gram
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Read.Word

/-! Compare the physical dynamic diagram and its signed reading in one observation. The order of the finite sample can exceed the coefficient range of the comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure

open Network Network.Flow Network.Flow.Mark WordJet
open Critical (Spacing)
open Reconcile.Dynamic (state dual erase packet rule evaluates pairing)
open Flow.Mark.Book (motion sphere)
open scoped Classical

variable {κ : Type} {F : Frame κ} (b : Book κ) (L : Space Direction →ₗ[Direction] Direction)
    (a B : Spacing) {v : Flow.Family} {t : F.Tone}

open Selection.Path.Series Meet.Resolvent
variable [Fintype κ] [DecidableEq κ]
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def AccurateAt (w : ℕ → ℝ) (b : Book κ) (L : Space Direction →ₗ[Direction] Direction)
    (o : F.Tables) (u : Wide)
    (R : Selection.Path.Series.Family ℕ X (Sequence (X × (E →L[ℝ] ℝ))))
    (p : Selection.Path.Series.Family ℕ X (Table.Map F.Tone))
    (s n : ℕ) (x : X) (k M : ℕ) (a : ℤ) (v : Flow.Family) : Prop :=
  testNorm k 1 (L (state b L (dual b L) F v) - Read.word o u R p s n x a v) ≤ w s^M

def Accurate (w : ℕ → ℝ) (b : Book κ) (L : Space Direction →ₗ[Direction] Direction)
    (o : F.Tables) (u : Wide)
    (R : Selection.Path.Series.Family ℕ X (Sequence (X × (E →L[ℝ] ℝ))))
    (p : Selection.Path.Series.Family ℕ X (Table.Map F.Tone))
    (s n : ℕ) (x : X) (k M : ℕ) (v : Flow.Family) : Prop :=
  AccurateAt w b L o u R p s n x k M 0 v

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure
end
