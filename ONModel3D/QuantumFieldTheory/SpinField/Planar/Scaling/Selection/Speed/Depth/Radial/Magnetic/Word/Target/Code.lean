module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Target.Range
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Survey

/-! Recover the original atom at each position of the ordered survey. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Target

open Critical Network Network.Diagram Cut
open Magnetic.Word.Geometry (site unit loc scene Accurate Fine Allowed Ready)
open Stress.Fixed.Construction.Mesh.Root.Block (width center)
open Stress (position)
open QFTInfra.Foundation (Point radius)
open scoped Classical

variable {s : Shape} {B L j : ℕ} {R τ : Spacing} {T A δ : ℝ} {X : Data s}
    {κ : Type} {F : Flow.Frame κ} {u : Atom s}

open Network.Flow.Mark (Book)
open Contact (Words marks)
open Survey (Index span)
open Real
variable {b : Book κ} {t : F.Tone} {w : Words t} {ε : ℝ}

def numbering (b : Book κ) (j : ℕ) (w : Words t) :
    Index (marks b t j w) ≃ Fin w.toList.length :=
  finCongr (List.length_map _)

def atom (w : Words t) (i : Index (marks b t j w)) := w.toList.get (numbering b j w i)

theorem atom_mem (i : Index (marks b t j w)) : atom w i ∈ w :=
  Multiset.mem_toList.mp (List.get_mem ..)

theorem at_index (hw : Ready ε t j w) (i : Index (marks b t j w)) :
    (marks b t j w).get i =
    (Collision.cell (Signal.step F j) (Signal.place F.ratio.val (scene t) (atom w i)),
      ⌊Short.size b.unit F.ratio.val (scene t) (atom w i) / (Signal.step F j).val⌋₊,
      Magnetic.Word.Geometry.color (scene t) (atom w i)) := by
  have he : (marks b t j w).get i =
      Short.mark b.unit (Signal.step F j) F.period F.ratio.val (scene t) (atom w i) := by
    have hmap {α β : Type} (l : List α) (f : α → β) (k : Fin (l.map f).length) :
        (l.map f).get k = f (l.get (Fin.cast (List.length_map _) k)) := by
      simp only [List.get_eq_getElem,List.getElem_map,Fin.val_cast]
    exact hmap w.toList (Short.mark b.unit (Signal.step F j) F.period F.ratio.val (scene t)) i
  rw [he,Short.mark_eq b.unit _ t _ (hw.safe.allowed _ (atom_mem i)),Short.size_eq]

theorem product (b : Book κ) (j : ℕ) (w : Words t) (f : Atom (Contact.form t) → ℝ) :
    (∏ i : Index (marks b t j w), f (atom w i)) = (w.map f).prod := by
  unfold atom
  rw [Fintype.prod_equiv (numbering b j w) _ (fun i => f (w.toList.get i)) (fun _ => rfl)]
  rw [← List.prod_ofFn,← Function.comp_def,← List.map_ofFn,List.ofFn_get]
  rw [← Multiset.prod_coe,← Multiset.map_coe,Multiset.coe_toList]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Target
end
