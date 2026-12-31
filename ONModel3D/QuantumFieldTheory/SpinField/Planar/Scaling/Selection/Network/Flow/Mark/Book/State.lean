module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Rule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Source.Guard
import Mathlib.Tactic.Linarith

/-! Open a legal family before applying the final word functional. The printed program has the same value and its state belongs to the separated interior span. -/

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

def code (w : Family) :=
  (b.scheme (form (kinds w))).program F.protect F.ratio.val (Tree.data w)

def state (w : Family) :=
  Source.value L (token J ∘ b.labels F.ratio (Tree.data w)) (key D) (b.code F w)

/-- Agreement on each legal family whose labels use the common period lattice. -/
def Printed (R : Family → J) : Prop :=
  ∀ w : Family, Legal F.protect F.ratio.val w.2 → F.Tuned w →
    R w = (b.code F w).finish (algebraMap ℝ J)
      (Cut.Free.slot L (b.labels F.ratio (Tree.data w)) (key D))

variable {F} {w : Family}

theorem state_eq {R : Family → J} (hr : b.Printed L D F R)
    (hw : Legal F.protect F.ratio.val w.2) (ht : F.Tuned w) :
    R w = L (b.state L D F w) := by
  rw [hr _ hw ht,state,Source.finish,Source.slot_token]

omit [Fintype κ] in
theorem bound (h : Fit F) : 2 ≤ F.protect := by linarith only [h.protect]

theorem evaluates (h : Fit F) (hw : Legal F.protect F.ratio.val w.2) :
    Tree.Evaluates F.protect F.ratio.val (b.rule L D F.ratio (token J))
      (Tree.nodes w) (b.state L D F w) :=
  (b.standard L D F.ratio (Tree.data w)).evaluates
    (one_lt_two.trans_le (bound h)) F.ratio_ge h.ratio hw

theorem interior (h : Fit F) (hw : Legal F.protect F.ratio.val w.2) :
    b.state L D F w ∈ inside J :=
  Source.interior b.unit L (key D) b.base b.inner b.outer F.ratio.property
    (valid_draw h.one F.ratio_ge h.ratio (P := kinds w) (fun _ => rfl) hw)
    (bound h) h.ratio b.small

theorem tagged (h : Fit F) (hw : Legal F.protect F.ratio.val w.2)
    {u : Leg} (hu : u.1 = 0) (hm : Sum.inl u ∈ Tree.nodes w) :
    ∃ V ∈ outside L, ∀ y, ∃ z, Tree.Evaluates F.protect F.ratio.val
      (b.rule L D F.ratio (Source.replace id u y)) (Tree.nodes w) z ∧ L z = V y := by
  rw [← Tree.items_draw,Tree.mem_items] at hm
  obtain ⟨q,hq⟩ := hm
  cases q with
  | inr i => contradiction
  | inl q =>
    have he : (Tree.data w).1 q = u := Sum.inl.inj hq
    subst u
    obtain ⟨V,hV,hg⟩ := Source.exterior b.unit L (key D) b.base b.inner b.outer F.ratio.property
      (valid_draw h.one F.ratio_ge h.ratio (P := kinds w) (fun _ => rfl) hw)
      (bound h) h.ratio b.small q hu
    exact ⟨V,hV,fun y => ⟨_,
      (b.modified L D F.ratio (Tree.data w) (Tree.item_injective h.one F.ratio_ge hw) q y).evaluates
        (one_lt_two.trans_le (bound h)) F.ratio_ge h.ratio hw,hg y⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book
end
