module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Accurate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Scope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Old
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Affine

/-! The same physical reader must work both on old diagrams and on templates centered at a prescribed physical point and read at a signed offset. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure

open Network Network.Flow Network.Flow.Mark
open WordJet (Direction)
open QFTInfra.Foundation (Point radius)
open Magnetic.Word.Geometry (Ready)
open Limb (lettersAt)
open Contact (Words)
open scoped Classical

variable {κ : Type} {F : Frame κ} {b : Book κ} {t : F.Tone} {j P : ℕ}
    {z : Point 2} {ε R : ℝ} {u : Words t} {w : Multiset Leg}
    {O : Multiset Leg → Prop}
    {L L' : Space Direction →ₗ[Direction] Direction}

open Selection.Path.Series Meet.Resolvent
variable [Fintype κ] [DecidableEq κ]
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Applied (w : ℕ → ℝ) (b : Book κ) (L : Space Direction →ₗ[Direction] Direction)
    (o : F.Tables) (u : Wide)
    (R : Selection.Path.Series.Family ℕ X (Sequence (X × (E →L[ℝ] ℝ))))
    (p : Selection.Path.Series.Family ℕ X (Table.Map F.Tone))
    (s : ℕ) (x : X) (k M : ℕ) (t₀ : F.Tone) (ε : ℝ) (j : ℕ)
    (y : Point 2) (d B : ℝ) (P : ℕ) : Prop where
  ordinary : ∀ (v : Flow.Family) (t : F.Tone), Scope t₀ t 0 0 v B →
    ∃ L', Agrees L L' (Old b t₀ ε j y d) P ∧
      ∀ n ≥ k, Accurate w b L' o u R p s n x k M v
  moved : ∀ (v : Flow.Family) (t : F.Tone) (z : Point 2) (a : ℤ),
    Scope t₀ t z a v B →
    ∃ L', Agrees (L.comp (affine Direction (z,F.tone a)).toLinearMap) L'
      (fun _ => False) P ∧ ∀ n ≥ k, AccurateAt w b L' o u R p s n x k M a v

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure
end
