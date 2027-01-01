module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Core
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Margin

/-! Both padded lists on the template are made of ordinary labels with a common leg unit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade

open Cut (Label label Combination)
open Critical (Spacing)
open Mark (Book)
open Stress.Insertion.Radial (energy energy_pos)
open scoped Classical

variable {κ : Type} {F : Frame κ}

def exposed (x : Label) : Pattern :=
  ⟨x.val.length,x.val.outer,x.val.label⟩

structure Layout (F : Frame κ) where
  low : Fin F.ends.count → Label
  high : Fin F.ends.count → Label
  inner : ∀ i, F.ends.inner i = Pattern.direct (low i)
  outer : ∀ i, F.ends.outer i = exposed (high i)

theorem layout_exists [Fintype κ] (b : Book κ) (he : F.ends = b.ends) :
    Nonempty (Layout F) := by
  have hI : ∀ i, ∃ x : Label, F.ends.inner i = Pattern.direct x := by
    rw [he]
    intro i
    change ∃ x, Ends.inward b.left b.right ((Fintype.equivFin _).symm i) = Pattern.direct x
    cases (Fintype.equivFin (Ends.Slot b.left b.right)).symm i with
    | inl j => exact ⟨label j.val.val,rfl⟩
    | inr j => exact ⟨Cut.blank,rfl⟩
  have hO : ∀ i, ∃ x : Label, F.ends.outer i = exposed x := by
    rw [he]
    intro i
    change ∃ x, Ends.outward b.left b.right ((Fintype.equivFin _).symm i) = exposed x
    cases (Fintype.equivFin (Ends.Slot b.left b.right)).symm i with
    | inl j =>
      refine ⟨Cut.blank,?_⟩
      exact congrArg (fun p => Pattern.mk 0 p Fin.elim0) (Subsingleton.elim _ _)
    | inr j => exact ⟨label j.val.val,rfl⟩
  choose f hf using hI
  choose g hg using hO
  exact ⟨f,g,hf,hg⟩

def plate (p : Pattern) (τ : Spacing) : Family :=
  ⟨p.size,fun j => .inl (p.point j,τ,p.color j)⟩

def direct (x : Label) := plate (Pattern.direct x)

def reverse (x : Label) := plate (exposed x)

theorem unit_plate (p : Pattern) (τ : Spacing) : p.at τ Frame.unit = plate p τ := by
  refine Sigma.ext rfl (heq_of_eq (funext fun i => ?_))
  change Sum.inl (0 + (1:ℝ) • p.point i,τ*Frame.unit.2,p.color i) =
    (Sum.inl (p.point i,τ,p.color i) : Item)
  rw [one_smul,zero_add,show τ*Frame.unit.2 = τ from Subtype.ext (mul_one _)]

namespace Layout

variable (q : Layout F)

theorem lower (i : Fin F.ends.count) : F.lowWord i = direct (q.low i) F.ends.unit := by
  rw [Frame.lowWord,q.inner,unit_plate]
  rfl

theorem upper (i : Fin F.ends.count) : F.topWord i Frame.unit.2 = reverse (q.high i) F.ends.unit := by
  change (F.ends.outer i).at F.ends.unit Frame.unit = _
  rw [q.outer,unit_plate]
  rfl

end Layout

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade
end
