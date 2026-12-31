module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Orbit.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Orbit.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.State
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Tree.Image

/-! Substituting an arbitrary source changes the input legs only. Thus signed substitution acts on the open state and unsigned substitution acts on the item labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book

open Speed.Depth.Radial.Magnetic.Word
open Recovery.Letter.Restart.Symmetry (Signed)
open Slot (ValidLocal)
open scoped Classical

variable {κ J : Type} [CommRing J] [Algebra ℝ J] (b : Book κ)
    (L : Space J →ₗ[J] J) (D : Module.End J (κ → J)) (F : Frame κ)
    (w : Family) (l : Leg → Space J)

def inputs : Cut.Atom (form (kinds w)) → Space J :=
  Sum.elim (l ∘ (Tree.data w).1)
    (fun z => token J (b.labels F.ratio (Tree.data w) (.inr z)))

variable [Fintype κ]

def edited : Space J := Source.value L (b.inputs F w l) (key D) (b.code F w)

variable {F w} (ha : Fit F)

include ha

theorem edited_evaluates (hw : Legal F.protect F.ratio.val w.2) :
    Tree.Evaluates F.protect F.ratio.val (b.rule L D F.ratio l) (Tree.nodes w)
      (b.edited L D F w l) := by
  have hi : b.Fixed F.ratio (Tree.data w) (b.inputs F w l) := fun _ => rfl
  exact (b.compatible L D F.ratio (Tree.data w) hi l (fun _ => rfl)).evaluates
    (one_lt_two.trans_le (bound ha)) F.ratio_ge ha.ratio hw

theorem edited_permute {u : ℝ} (hw : ValidLocal F u w) (g : Signed (Fin 2)) :
    b.edited L D F w (token J ∘ Orbit.recolor g) = b.state L D F (Orbit.permute g w) := by
  have hh := (b.edited_evaluates L D (token J ∘ Orbit.recolor g) ha hw.1).image
    (MonoidHom.id (Space J)) (R' := b.rule L D F.ratio (token J))
    (Orbit.injective g) (Orbit.within g _ _) (by intro i _ y; rcases i with z | ⟨z,r,n⟩ <;> rfl)
  rw [← Orbit.nodes] at hh
  exact hh.unique (b.evaluates L D ha (Orbit.valid g hw).1) ha.one F.ratio_ge

variable {b L D}

theorem edited_sign (hw : Legal F.protect F.ratio.val w.2) {g : Signed (Fin 2)}
    (he : F.ends = b.ends) (hd : ∀ y, gram F L (D y) = y) (hs : Similar L)
    (hi : Orbit.Invariant b J) (hg : Keeps L g) :
    sign J g (b.state L D F w) = b.edited L D F w (sign J g ∘ token J) := by
  let R := b.rule L D F.ratio (sign J g ∘ token J)
  have hr (i : Item) (_ : i ∈ Tree.nodes w) (y : Space J) :
      R (id i) (sign J g y) = sign J g (b.rule L D F.ratio (token J) i y) := by
    rcases i with z|⟨z,r,n⟩
    · exact (map_mul (sign J g) (token J z) y).symm
    exact (sign_packet he hd hs hi hg F.ratio (z,r) y (n+1)).symm
  have hh := (b.evaluates L D ha hw).image (sign J g).toMonoidHom (R' := R)
    Function.injective_id (fun _ _ => Iff.rfl) hr
  rw [Finset.image_id] at hh
  exact hh.unique (b.edited_evaluates L D _ ha hw) ha.one F.ratio_ge

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book
end
