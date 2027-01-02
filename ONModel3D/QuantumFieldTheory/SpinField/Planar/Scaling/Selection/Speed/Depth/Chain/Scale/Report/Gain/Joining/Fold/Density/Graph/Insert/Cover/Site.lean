module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Restore.Index
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Tile.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Layer.Price
import Mathlib.Tactic.Linarith

/-! Only printed template positions occur in the finite program.
The set of candidate centers grows linearly in the size of the
original diagram. It covers every occurrence, including a point
which belongs to more than one printed word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Insertion.Cover

open Finset Network Diagram
open Flow.Mark (Book)
open Magnetic.Word.Geometry (Ready Allowed scene loc scale)
open QFTInfra.Foundation (Point radius)
open Contact (Words form)
open Relay.Restore (positions)
open Lag.Puncture
open scoped Classical

variable {κ : Type} [Fintype κ] {s : Shape} {F : Flow.Frame κ}
    {t : F.Tone} {b : Book κ} {u : Words t} {ε : ℝ} {j : ℕ}

def actual (b : Book κ) : Cut.Atom s → Prop
  | .inl _ => True
  | .inr (_,_,p,_) => p ∈ positions b

def Known (b : Book κ) {s : Shape} (u : Multiset (Cut.Atom s)) : Prop :=
  ∀ a ∈ u, actual b a

def sites (b : Book κ) (t : F.Tone) : Finset (Point 2) :=
  (univ.image (fun i : Leg (form t) => ((scene t).1 i).1)) ∪
  (((univ : Finset (Mark (form t))) ×ˢ positions b).image fun e =>
    ((scene t).2 e.1.1).1 + scale F.ratio.val (scene t) e.1.1 e.1.2.val • e.2)

theorem size (b : Book κ) (t : F.Tone) :
    ((sites b t).card : ℝ) ≤ (1 + (positions b).card) * F.size t := by
  have h : (sites b t).card ≤ endpoints (form t) + marks (form t)*(positions b).card := by
    refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
    · refine card_image_le.trans ?_
      rw [card_univ,Fintype.card_fin,endpoints]
      exact Nat.le_add_right _ _
    refine card_image_le.trans_eq ?_
    rw [card_product,card_univ,card_mark]
  rw [form,Flow.endpoints_form,Flow.marks_form] at h
  change _ ≤ t.val.val.1 + Flow.count t.val.val.2 * (positions b).card at h
  refine (Nat.cast_le (α := ℝ) |>.mpr h).trans ?_
  rw [Nat.cast_add,Nat.cast_mul,add_mul,one_mul,mul_comm _ (F.size t)]
  exact add_le_add (Contact.endpoints t) (mul_le_mul_of_nonneg_right (Layer.count_le t)
    (Nat.cast_nonneg _))

theorem mem_sites {i : Cut.Atom (form t)} (ha : Allowed i) (h : actual b i) :
    loc F.ratio.val (scene t) i ∈ sites b t := by
  rcases i with v|⟨v,l,p,c⟩
  · exact mem_union_left _ (mem_image.mpr ⟨v,mem_univ _,rfl⟩)
  exact mem_union_right _ (mem_image.mpr ⟨(⟨v,⟨l,ha.1⟩⟩,p),
    mem_product.mpr ⟨mem_univ _,h⟩,rfl⟩)

theorem Known.center (h : Known b u) (hu : Ready ε t j u) (i : Fin u.toList.length) :
    Tile.center u i ∈ sites b t := by
  have hi := Multiset.mem_toList.mp (List.get_mem u.toList i)
  exact mem_sites (hu.safe.allowed _ hi) (h _ hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Insertion.Cover
end
