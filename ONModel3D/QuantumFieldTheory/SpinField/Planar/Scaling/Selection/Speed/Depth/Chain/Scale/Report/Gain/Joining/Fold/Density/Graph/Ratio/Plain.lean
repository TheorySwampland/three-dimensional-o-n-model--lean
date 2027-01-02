module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Ratio.Original
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Survey
import Mathlib.Tactic.Linarith

/-! On an unmarked diagram the contact program reads precisely the original word. Injectivity of the physical labels lets an arbitrary set of slot values be used in the same identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Ratio

open Critical Network Network.Flow Finset
open Network.Flow.Mark (Book Leg)
open QFTInfra.Foundation (Point radius)
open Magnetic.Word.Geometry (Ready Allowed scene)
open Contact (Words)
open WordJet PowerSeries
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {b : Book κ} {t : F.Tone}
    {v : Flow.Family} {a d : Spacing} {s j k n m : ℕ} {ε : ℝ}

theorem distinct (hf : Fit F) (hp : Plain t.val.val) (b : Book κ) :
    Function.Injective (b.labels F.ratio (scene t)) := by
  have h : IsEmpty (Diagram.Chain (Contact.form t)) :=
    ⟨fun i => pick_chained (kinds t.val.val) i (hp _)⟩
  rintro (i|⟨i,_⟩) (l|⟨l,_⟩) he
  · let S := single (kinds t.val.val)
    by_contra hn
    have ha := apart hf hp (pick S i) (pick S l)
      ((pick S).injective.ne (fun h => hn (congrArg Sum.inl h)))
    change (t.val.val.2 (pick S i)).pin = (t.val.val.2 (pick S l)).pin at he
    rw [he,sub_self,Mobius.Table.radius_zero] at ha
    have hl := mul_pos hf.pos (t.val.val.2 (pick S l)).pin.2.1.property
    exact ha.not_ge (add_pos hl hl).le
  · exact isEmptyElim l
  · exact isEmptyElim i
  exact isEmptyElim i

variable [Fintype κ] [DecidableEq κ]

theorem ordinary_state (hf : Fit F) (hl : Legal F.protect F.ratio.val v.2)
    (hp : Plain v) (b : Book κ)
    (L : Flow.Mark.Space Direction →ₗ[Direction] Direction) :
    Reconcile.Dynamic.state b L (Reconcile.Dynamic.dual b L) F v =
      Flow.Mark.word Direction v := by
  have hv := Reconcile.Dynamic.evaluates b L (Reconcile.Dynamic.dual b L) hf hl
  have hw := Flow.Mark.Tree.evaluates_plain (J := Direction)
    (R := Reconcile.Dynamic.rule b L (Reconcile.Dynamic.dual b L) F.ratio) hf.one F.ratio_ge hp hl
    (fun z => by rw [Reconcile.Dynamic.rule,mul_one])
  exact hv.unique hw hf.one F.ratio_ge

theorem finish (hf : Fit F) (hp : Plain t.val.val) (b : Book κ) (g : Words t → Direction) :
    (Contact.code b t).finish C (Contact.fill b t g) = g (atoms t) := by
  let f := b.labels F.ratio (scene t)
  let v : Multiset Flow.Mark.Leg → Direction := Function.extend (Multiset.map f) g 0
  let L := Cut.Free.functional v
  have he (w : Words t) : L (w.map (Flow.Mark.token Direction ∘ f)).prod = g w :=
    (Cut.Free.functional_product v f w).trans ((Multiset.map_injective
      (distinct hf hp b)).extend_apply _ _ _)
  have hy : Reconcile.Dynamic.physical b L t = g := funext he
  rw [← hy,Reconcile.Dynamic.finish,ordinary_state hf t.val.property.1 hp]
  change L (Flow.Mark.word Direction t.val.val) = L ((atoms t).map (Flow.Mark.token Direction ∘ f)).prod
  have ho : L (Flow.Mark.word Direction t.val.val) = v (pins t.val.val) :=
    Cut.Free.functional_finset v (fun i => (t.val.val.2 i).pin) univ
  exact ho.trans ((congrArg v (labels b hp)).symm.trans (Cut.Free.functional_product v f _).symm)

theorem plain (hf : Fit F) (hp : Plain t.val.val) (b : Book κ)
    {X : Type} (p : ℕ → ℕ → List Signal.Mark → X → Direction) (s j : ℕ) :
    Short.read b.unit b.base b.left b.right p s j t = p s j (Contact.marks b t j (atoms t)) := by
  funext x
  change (Contact.code b t).finish C (Short.slot b.unit b.base b.left b.right p s j t x) = _
  rw [Contact.fill_eq]
  exact finish hf hp b (Contact.probe b p s j t x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Ratio
end
