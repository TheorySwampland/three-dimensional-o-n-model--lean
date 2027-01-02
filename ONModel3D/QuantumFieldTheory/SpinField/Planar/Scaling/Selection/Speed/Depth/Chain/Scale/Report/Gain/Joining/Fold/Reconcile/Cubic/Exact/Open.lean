module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Cubic.Exact.Carry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Wall

/-! Evaluate the cut program in the free algebra of its actual atoms.
The independent wall pairing uses the same functional as every closed factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic.Exact

open Network Network.Diagram WordJet PowerSeries Finset
open Network.Flow.Mark (Book)
open Cut (Atom Key Program Wall)
open Cut.Free (functional)
open scoped Classical

variable {s : Shape} {κ : Type} [Fintype κ] [DecidableEq κ]

abbrev Script (s : Shape) (κ : Type) := Program (Atom s) (Key s κ)

def gate (b : Book κ) (f : ReadingAt s) (q : Key s κ) : Direction :=
  Arm.inverse (((b.scheme s).wall q.1 q.2.1).matrix C f) q.2.2.1 q.2.2.2

def value (b : Book κ) (f : ReadingAt s) (P : Script s κ) : AlgebraAt s :=
  Cut.Free.value C (functional f) id (gate b f) P

theorem finish (b : Book κ) (f : ReadingAt s) (P : Script s κ) :
    functional f (value b f P) = P.finish C (Sum.elim f (gate b f)) := by
  rw [value,Cut.Free.finish]
  have he : Cut.Free.slot (functional f) id (gate b f) = Sum.elim f (gate b f) := by
    funext z
    rcases z with w|q
    · rw [Cut.Free.slot_word,Multiset.map_id]
      rfl
    rfl
  rw [he]

theorem weight (b : Book κ) (f : ReadingAt s) (P : Script s κ) (hp : P.plain) :
    functional f (value b f P) = P.mean C f := by
  rw [finish,Program.finish_eq hp]
  rfl

theorem product (b : Book κ) (f : ReadingAt s) (P Q : Script s κ) :
    value b f (P.mul Q) = value b f P * value b f Q := by
  rw [value,Cut.Free.value,Program.value_mul]
  rfl

theorem word (b : Book κ) (f : ReadingAt s) (w : Multiset (Atom s)) :
    value b f (Program.word w) = AddMonoidAlgebra.single w 1 := by
  rw [value,Cut.Free.value,Program.value_word,Cut.Free.product,Multiset.map_id]

theorem template {ι : Type} [Fintype ι] (b : Book κ) (f : ReadingAt s)
    (u : ι → ℝ) (w : ι → Multiset (Atom s)) :
    value b f (Program.combine u (fun i => Program.word (w i))) =
      ∑ i, C (u i) • (AddMonoidAlgebra.single (w i) 1 : AlgebraAt s) := by
  rw [value,Cut.Free.value,Program.value_combine]
  refine sum_congr rfl fun i _ => ?_
  rw [RingHom.comp_apply,← Algebra.smul_def,Program.value_word,Cut.Free.product,Multiset.map_id]

theorem gram (b : Book κ) (f : ReadingAt s) (i : Chain s) (j : ℕ) (k l : κ) :
    ((b.scheme s).wall i j).matrix C f k l =
      functional f (value b f (((b.scheme s).wall i j).outside k) *
        value b f (((b.scheme s).wall i j).inside l)) := by
  rw [← product,weight _ _ _ (by intro; rfl)]
  rfl

theorem merge (b : Book κ) (f : ReadingAt s) (D : Finset (Branch s)) (P : Branch s → Script s κ) :
    value b f (Cut.Scheme.merge D P) = ∏ i ∈ D, value b f (P i) := by
  rw [value,Cut.Free.value,Cut.Scheme.value_merge]
  rfl

theorem closed {F : Flow.Frame κ} (b : Book κ) (t : F.Tone) (f : Contact.Words t → Direction) :
    functional f (value b f (Contact.code b t)) =
      (Contact.code b t).finish C (Contact.fill b t f) := by
  rw [finish]
  have he : Sum.elim f (gate b f) = Contact.fill b t f := by
    funext z
    rcases z with w|⟨i,j,k,l⟩ <;> rfl
  rw [he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic.Exact
end
