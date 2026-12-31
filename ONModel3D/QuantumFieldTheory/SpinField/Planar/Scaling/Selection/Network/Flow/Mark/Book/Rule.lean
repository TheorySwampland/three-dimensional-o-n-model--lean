module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Place
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Source.Outlet

/-! An arbitrary substitution on the input legs commutes with the recursive evaluation by items. -/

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

variable [Fintype κ] {a}

theorem packet_wall (ha : b.Fixed B x a) (i : Diagram.Chain s)
    (P : Cut.Program (Cut.Atom s) (Cut.Key s κ)) (n : ℕ) :
    Source.value L a (key D) (Cut.Wall.packet ((b.scheme s).wall i) P n) =
      b.packet L D B (x.2 i) (Source.value L a (key D) P) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Cut.Wall.packet,Source.erase,packet,erase,ih]
    simp only [b.front_wall L D B x ha,b.rear_wall L D B x ha]
    rfl

theorem compatible (ha : b.Fixed B x a) (l : Leg → Space J)
    (hl : ∀ i, l (x.1 i) = a (.inl i)) :
    Source.Compatible L a (key D) (b.rule L D B l) (b.scheme s) x := by
  constructor
  · intro i
    rw [rule,mul_one,hl]
    rfl
  exact fun i P => (b.packet_wall L D B x ha i P _).symm

theorem standard :
    Source.Compatible L (token J ∘ b.labels B x) (key D) (b.rule L D B (token J)) (b.scheme s) x :=
  b.compatible L D B x (fun _ => rfl) (token J) (fun _ => rfl)

theorem modified (hi : Function.Injective (Tree.item x)) (q : Diagram.Leg s) (y : Space J) :
    Source.Compatible L (Source.replace (b.labels B x) (.inl q) y) (key D)
      (b.rule L D B (Source.replace id (x.1 q) y)) (b.scheme s) x := by
  refine b.compatible L D B x (by intro u; simp [Source.replace]) _ fun i => ?_
  have hh : x.1 q = x.1 i ↔ q = i :=
    ⟨fun e => Sum.inl.inj (@hi (.inl q) (.inl i) (congrArg Sum.inl e)),fun e => e ▸ rfl⟩
  simp only [Source.replace,hh,Sum.inl.injEq,id_eq,labels,Cut.label_leg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book
end
