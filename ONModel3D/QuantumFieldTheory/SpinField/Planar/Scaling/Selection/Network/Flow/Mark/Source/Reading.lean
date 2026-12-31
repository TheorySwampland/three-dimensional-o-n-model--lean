module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Source.Operation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Tree.Build

/-! After substitution, a family program is evaluated by the item recursion if the legs and packets agree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Source

open Finset
open Speed.Depth.Radial.Magnetic.Word.Cut (Program Wall)
open Speed.Depth.Radial.Magnetic.Word
open scoped Classical

variable {α β ι κ J : Type} [CommRing J] [Algebra ℝ J]
    (L : Space J →ₗ[J] J) (a : α → Space J) (g : β → J)

variable [Fintype κ] {A B : ℝ} {σ : Diagram.Shape} (R : Item → Space J → Space J)
    (S : Cut.Scheme σ α β κ) (x : Diagram.Data σ)

structure Compatible : Prop where
  leg : ∀ i, R (.inl (x.1 i)) 1 = a (S.leg i)
  chain : ∀ i P, R (.inr ((x.2 i).1,(x.2 i).2,σ.2.2 i)) (value L a g P) =
    value L a g (Wall.packet (S.wall i) P (σ.2.2 i+1))

variable {L a g R S x}

theorem Compatible.branch (h : Compatible L a g R S x) (hA : 1 < A) (hB : A^2 < B)
    (i : Diagram.Branch σ) :
    value L a g (S.branch A B x i) = R (Tree.item x i)
      (Tree.merge A B x (fun j => value L a g (S.branch A B x j)) (some i)) := by
  rw [congrFun (S.branch_eq hA hB x) i]
  cases i with
  | inl i =>
    rw [Cut.Scheme.step,word,Multiset.map_singleton,Multiset.prod_singleton,
      Tree.merge,Diagram.Forest.no_child_leg hA hB,prod_empty,Tree.item,h.leg]
  | inr i =>
    rw [Cut.Scheme.step,Tree.merge,Tree.item,← merge,h.chain]

theorem Compatible.evaluates {w : Family} {S : Cut.Scheme (form (kinds w)) α β κ}
    (h : Compatible L a g R S (Tree.data w))
    (hA : 1 < A) (hB : 1 ≤ B) (hAB : A^2 < B) (hw : Legal A B w.2) :
    Tree.Evaluates A B R (Tree.nodes w) (value L a g (S.program A B (Tree.data w))) := by
  rw [Cut.Scheme.program,merge]
  exact Tree.build_draw hA.le hB hw (v := fun i => value L a g (S.branch A B (Tree.data w) i))
    (h.branch hA hAB)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Source
end
