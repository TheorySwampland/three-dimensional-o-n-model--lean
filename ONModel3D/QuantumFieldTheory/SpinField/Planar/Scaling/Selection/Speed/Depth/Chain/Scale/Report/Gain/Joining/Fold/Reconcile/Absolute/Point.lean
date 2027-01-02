module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Shift.Mark
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Survey
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Place
public import Mathlib.Data.List.Forall2
import Mathlib.Tactic.Linarith

/-! Round an unshifted physical label and compare it with the common origin used in the contact program. The reference index and color are unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Absolute

open Critical Network Finset
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Flow.Mark (Leg Book)
open Magnetic.Word.Geometry (Ready scene Allowed)
open QFTInfra.Foundation (Point radius)
open Contact (marks Words)
open Survey (Index)
open scoped Classical

variable {κ : Type} {F : Flow.Frame κ} {b : Book κ} {d r ρ : Spacing}
    {t : F.Tone} {u : Words t} {ε : ℝ} {m j k n : ℕ}

def point (d : Spacing) (z : Network.Flow.Mark.Leg) : Signal.Mark :=
  (Collision.cell d z.1,⌊z.2.1.val/d.val⌋₊,z.2.2)

def labels (b : Book κ) (t : F.Tone) := b.labels F.ratio (scene t)

def list (b : Book κ) (t : F.Tone) (j : ℕ) (u : Words t) : List Signal.Mark :=
  u.toList.map (point (Signal.step F j) ∘ labels b t)

def translation (t : F.Tone) (j : ℕ) :=
  Collision.cell (Signal.step F j) (-Signal.shift F.ratio.val (scene t))

private theorem sum_cell (d : Spacing) (x y : Point 2) :
    ‖Collision.cell d (x+y) - (Collision.cell d x + Collision.cell d y)‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k => ?_
  change ‖⌊(x k+y k)/d.val⌋ - (⌊x k/d.val⌋+⌊y k/d.val⌋)‖ ≤ 1
  rw [add_div,Int.norm_eq_abs]
  have he : |⌊x k/d.val + y k/d.val⌋ - (⌊x k/d.val⌋ + ⌊y k/d.val⌋)| ≤ (1:ℤ) := by
    have := Int.floor_add_eq_or (x k/d.val) (y k/d.val)
    rw [abs_le]
    omega
  exact_mod_cast he

theorem aligned (b : Book κ) (m : ℕ) (hu : Ready ε t j u) :
    List.Forall₂ (Shift.Close m) (marks b t j u) ((list b t j u).map (Shift.move (translation t j))) := by
  rw [marks,Short.code,list,List.map_map,List.forall₂_map_left_iff,List.forall₂_map_right_iff,
    List.forall₂_same]
  intro z hz
  have ha := hu.safe.allowed z (Multiset.mem_toList.mp hz)
  simp only [Short.mark_eq b.unit _ t z ha,Shift.move,Function.comp_apply,point,labels,
    Book.labels,Cut.label_color,Cut.label_loc]
  refine ⟨rfl,?_⟩
  unfold Signal.place translation
  rw [sub_eq_neg_add (Magnetic.Word.Geometry.loc _ _ _) (Signal.shift _ _)]
  exact (sum_cell _ _ _).trans ((by norm_num : (1:ℝ) ≤ 4).trans
    (le_mul_of_one_le_right (by norm_num) (Nat.one_le_cast.mpr (width_pos m))))

def index (b : Book κ) (t : F.Tone) (j : ℕ) (u : Words t) :
    Index (list b t j u) ≃ Fin u.toList.length := finCongr (List.length_map _)

def atom (b : Book κ) (t : F.Tone) (j : ℕ) (u : Words t) (i : Index (list b t j u)) :=
  u.toList.get (index b t j u i)

theorem mem (i : Index (list b t j u)) : atom b t j u i ∈ u :=
  Multiset.mem_toList.mp (List.get_mem ..)

theorem get (i : Index (list b t j u)) :
    (list b t j u).get i = point (Signal.step F j) (labels b t (atom b t j u i)) := by
  have hmap {α β : Type} (w : List α) (g : α → β) (k : Fin (w.map g).length) :
      (w.map g).get k = g (w.get (Fin.cast (List.length_map _) k)) := by
    simp only [List.get_eq_getElem,List.getElem_map,Fin.val_cast]
  exact hmap u.toList (point (Signal.step F j) ∘ labels b t) i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Absolute
end
