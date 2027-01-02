module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Build
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Tree.Wrap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Arm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.State

/-! Record the actual branches and retain the input period when a chain is cut after a selected mark. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Transfer.Fragment

open Critical Finset
open Network Network.Flow
open Network.Flow.Mark (Book Leg token)
open QFTInfra.Foundation (Point radius)
open Chain.Scale.Report.Gain.Joining
open Depth.Radial.Magnetic.Word
open Network.Diagram (Shape Chain Branch first last center size)
open Diagram.Forest (children subtree)
open Spherical.Mixed
open Spherical.Mixed.Interior (domain)
open scoped Classical

variable {κ : Type} {s : Shape} {F : Frame κ} {x : Diagram.Data s}
    {i : Chain s} {j : Branch s} {n : ℕ}

structure Drawn (F : Frame κ) (x : Diagram.Data s) : Prop where
  valid : Diagram.Valid F.protect F.ratio.val x
  one : Function.Injective (Mark.Tree.item x)
  legal : Legal F.protect F.ratio.val (Mark.Tree.item x)
  tuned : ∀ j, F.period ^ (F.octave (Mark.Tree.item x j).first) = (Mark.Tree.item x j).first

theorem drawn (ha : Fit F) {w : Family}
    (hw : Legal F.protect F.ratio.val w.2) (ht : F.Tuned w) :
    Drawn F (Mark.Tree.data w) := by
  refine ⟨valid_draw ha.one F.ratio_ge ha.ratio (P := kinds w) (fun _ => rfl) hw,
    Mark.Tree.item_injective ha.one F.ratio_ge hw,?_,?_⟩
  · intro i j hij
    rw [Mark.Tree.item_draw,Mark.Tree.item_draw]
    refine hw (fun h => hij (Mark.Tree.item_injective ha.one F.ratio_ge hw ?_))
    rw [Mark.Tree.item_draw,Mark.Tree.item_draw,h]
  intro i
  rw [Mark.Tree.item_draw]
  exact ht _

theorem Drawn.copy (h : Drawn F x) :
    Interior.Copy F.protect F.ratio.val x (.inr i) (Mark.Tree.item x) :=
  ⟨h.one.injOn,fun _ _ _ _ => Mark.Tree.item_within ..⟩

variable (F x i)

def atIndex (k : Fin (domain F.protect F.ratio.val x (Sum.inr i)).card) := ((domain F.protect F.ratio.val x (Sum.inr i)).equivFin.symm k).val

def core : Family := ⟨(domain F.protect F.ratio.val x (Sum.inr i)).card,fun k => (Mark.Tree.item x) (atIndex F x i k)⟩

def clipped (n : ℕ) := Flow.join (Flow.ring (x.2 i) n) (core F x i)

theorem member (k : Fin (domain F.protect F.ratio.val x (Sum.inr i)).card) : atIndex F x i k ∈ (domain F.protect F.ratio.val x (Sum.inr i)) :=
  ((domain F.protect F.ratio.val x (Sum.inr i)).equivFin.symm k).property

theorem core_nodes :
    Mark.Tree.nodes (core F x i) = (domain F.protect F.ratio.val x (Sum.inr i)).image (Mark.Tree.item x) := by
  ext p
  rw [Mark.Tree.mem_nodes,mem_image]
  constructor
  · rintro ⟨k,rfl⟩
    exact ⟨_,member F x i k,rfl⟩
  rintro ⟨j,hj,rfl⟩
  refine ⟨(domain F.protect F.ratio.val x (Sum.inr i)).equivFin ⟨j,hj⟩,?_⟩
  change (Mark.Tree.item x) (atIndex F x i _) = (Mark.Tree.item x) j
  rw [atIndex,Equiv.symm_apply_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Transfer.Fragment
end
