module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Cut.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Cut.Group

/-! The exterior of the finite drawing can be chosen before
the measurements and before the insertion point. Each marked wall
still uses its own measured inverse and its own two printed lists. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Seam

open Finset Cut Network Diagram WordJet PowerSeries
open Network.Flow.Mark (Book)
open Contact (Words form wall fill)
open scoped Classical

variable {κ : Type} [Fintype κ] [DecidableEq κ] {F : Flow.Frame κ}

abbrev Context (t : F.Tone) := Branch (form t) → Program (Atom (form t)) (Contact.Gates t)

def measured (b : Book κ) (t : F.Tone) (E : Context t)
    (f h : Words t → Direction) (i : Chain (form t)) (l : ℕ) (inside : Bool) :=
  let u := fill b t f
  let v := slots b t f h
  let A := upper (b.scheme (form t)) E i l
  let P := lower (b.scheme (form t)) F.protect F.ratio.val (Tree.drawing t.val.val) i l
  term (projected F.ends (Arm.inverse ((wall b t i l).matrix C f))) (panelMatrix i l F.ends h)
    (fun a => cap i l u v u A (F.ends.inner a))
    (fun a => cap i l u v u P (F.ends.outer a))
    (fun a => cap i l u v v A (F.ends.inner a))
    (fun a => cap i l u v v P (F.ends.outer a)) inside

theorem observed (b : Book κ) (t : F.Tone) (he : F.ends = b.ends)
    (ha : 1 < F.protect) (hb : F.protect^2 < F.ratio.val) :
    ∃ E : Context t, Routed (b.scheme (form t)) F.protect F.ratio.val (Tree.drawing t.val.val) E ∧
      ∀ (f h : Words t → Direction) (inside : Chain (form t) → ℕ → Bool),
      differential b t f h =
        selected (b.scheme (form t)) F.protect F.ratio.val (Tree.drawing t.val.val) E
          (fill b t f) (slots b t f h) inside +
        ∑ i : Chain (form t), ∑ l ∈ range ((form t).2.2 i+1), measured b t E f h i l (inside i l) := by
  have hx : Diagram.Valid F.protect F.ratio.val (Tree.drawing t.val.val) :=
    Flow.valid_draw ha.le (one_le_pow₀ F.period_gt.le) hb (fun _ => rfl) t.val.property.1
  obtain ⟨E,hE⟩ := exists_routed (b.scheme (form t)) hx ha hb
  refine ⟨E,hE,fun f h inside => ?_⟩
  have hw : ∀ i l, Plain (wall b t i l) := fun _ _ => ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  refine (hE.grouped (fill b t f) (slots b t f h) inside hx ha hb hw).trans ?_
  refine congrArg (selected (b.scheme (form t)) F.protect F.ratio.val (Tree.drawing t.val.val) E
    (fill b t f) (slots b t f h) inside + ·) ?_
  refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_
  exact projected_term b i l (fill b t f) (slots b t f h)
    (upper (b.scheme (form t)) E i l)
    (lower (b.scheme (form t)) F.protect F.ratio.val (Tree.drawing t.val.val) i l)
    (Arm.inverse ((wall b t i l).matrix C f)) h
    (inside i l) (fun _ _ => rfl) (fun _ _ => rfl) F.ends he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Seam
end
