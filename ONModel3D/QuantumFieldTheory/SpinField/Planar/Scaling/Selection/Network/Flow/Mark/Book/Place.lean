module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Erase
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Source.Reading

/-! Evaluating a wall term places its direct and reflected words at the physical sphere. A substitution on original legs leaves this calculation unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book

open Speed.Depth.Radial.Magnetic.Word
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open scoped Classical

variable {κ J : Type} [CommRing J] [Algebra ℝ J]
    (b : Book κ) (L : Space J →ₗ[J] J)

variable (D : Module.End J (κ → J)) (B : Spacing) {s : Diagram.Shape}
    (x : Diagram.Data s) (a : Cut.Atom s → Space J)

def labels (u : Cut.Atom s) := Cut.label b.unit B.val B.property x u

def Fixed : Prop := ∀ u, a (.inr u) = token J (b.labels B x (.inr u))

open Stress.Insertion.Radial (Word)

variable {a} (ha : b.Fixed B x a)

include ha

omit [Algebra ℝ J] in
theorem place (i : Diagram.Chain s) (j : ℕ) (w : Word) (z : Fin w.length → Point 2) :
    ((Cut.points i j w z).map a).prod =
      word J ((⟨w.length,z,w.label⟩ : Pattern).at b.unit (sphere B (x.2 i) j)) := by
  rw [Cut.points,Multiset.map_map]
  change (∏ k : Fin w.length, a (.inr (i,j,z k,w.label k))) = _
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [ha]
  refine congrArg (token J) (Prod.ext rfl (Prod.ext (Subtype.ext ?_) rfl))
  change ((x.2 i).2.val * B.val ^ j) * b.unit.val = b.unit.val * ((x.2 i).2.val * B.val ^ j)
  exact mul_comm _ _

theorem front_wall (i : Diagram.Chain s) (j : ℕ) (k : κ) :
    Source.value L a (key D) (((b.scheme s).wall i j).inside k) =
      b.front J (sphere B (x.2 i) j) k := by
  rw [scheme,Cut.scheme]
  dsimp only
  rw [Source.combine,front]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Source.word,b.place B x ha]
  rfl

theorem rear_wall (i : Diagram.Chain s) (j : ℕ) (k : κ) :
    Source.value L a (key D) (((b.scheme s).wall i j).outside k) =
      b.rear J (sphere B (x.2 i) j) k := by
  rw [scheme,Cut.scheme]
  dsimp only
  rw [Source.combine,rear]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Source.word,b.place B x ha]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book
end
