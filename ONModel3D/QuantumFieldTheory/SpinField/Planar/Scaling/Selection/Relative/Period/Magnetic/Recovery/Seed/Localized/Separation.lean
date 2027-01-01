module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Program
import Mathlib.Tactic.Linarith

/-! Every companion of the distinguished input in a cut word lies strictly outside the unit ball. Otherwise move the input to that point, contradicting the separation of the unchanged circuit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized

open Network Network.Flow Network.Flow.Mark
open Speed.Depth.Radial.Magnetic.Word
open Critical (Spacing)
open QFTInfra.Foundation (Point radius)
open Filter Finset
open scoped Topology Classical

variable {A B : ℝ} {w : Family} {t u : Leg}

variable {κ : Type} [Fintype κ] {F : Network.Flow.Frame κ}
    (b : Book κ) {q : Diagram.Leg (form (kinds w))}

theorem survives (hf : Fit F) (hw : Legal F.protect F.ratio.val w.2)
    (hc : ClearAt F.protect F.ratio.val w t) (ht : Tree.Near F.protect F.ratio.val (.inl t))
    (hu : Accepts F.protect F.ratio.val w t u)
    (i : (b.code F w).I) {z : Multiset (Cut.Atom (form (kinds w)))}
    (hz : Sum.inl z ∈ (b.code F w).factors i) :
    Source.Distinct (b.labels F.ratio (redraw w t u)) z := by
  have he := program_eq (b.scheme _) (redraw_inside hf.one F.ratio_ge hc ht hu)
  obtain ⟨ε,hε⟩ := Geometry.margin b.inner b.outer
  have hs := hε.program b.base
    (redraw_valid hf.one F.ratio_ge hf.ratio hw hu) (Book.bound hf) hf.ratio b.small
  unfold Book.scheme at he
  rw [he] at hs
  exact Source.distinct b.unit F.ratio.property hε.positive.le (hs.factors i _ hz)

theorem separated_word (hf : Fit F) (hw : Legal F.protect F.ratio.val w.2)
    (hc : ClearAt F.protect F.ratio.val w t) (ht : Tree.Near F.protect F.ratio.val (.inl t))
    (hq : (Tree.data w).1 q = t) (i : (b.code F w).I)
    {z : Multiset (Cut.Atom (form (kinds w)))}
    (hz : Sum.inl z ∈ (b.code F w).factors i) (hm : Sum.inl q ∈ z) :
    ∀ a ∈ z, a ≠ Sum.inl q → 1 < radius (b.labels F.ratio (Tree.data w) a).1 := by
  intro a ha hn
  rw [Book.labels,Cut.label_loc]
  by_contra! h
  obtain ⟨u,hu,h⟩ := acceptable hf.one F.ratio_ge hc h
  have hd := survives b hf hw hc ht h i hz
  refine hn (hd.separate _ ha _ hm ?_)
  rw [Book.labels,Cut.label_loc,redraw_loc hf.one F.ratio_ge hw hq hn]
  change _ = ((redraw w t u).1 q).1
  rw [redraw_center hq,hu]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized
end
