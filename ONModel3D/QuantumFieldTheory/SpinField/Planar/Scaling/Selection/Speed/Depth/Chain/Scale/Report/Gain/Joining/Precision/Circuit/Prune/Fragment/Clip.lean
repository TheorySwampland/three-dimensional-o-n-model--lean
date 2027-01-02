module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Fragment.Domain

/-! Clipping the outer chain retains legality and period quantization at every depth. -/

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

theorem core_legal (h : Drawn F x) (i : Chain s) :
    Legal F.protect F.ratio.val (core F x i).2 := by
  intro j k hjk
  have hn : atIndex F x i j ≠ atIndex F x i k :=
    fun he => hjk ((domain F.protect F.ratio.val x (Sum.inr i)).equivFin.symm.injective (Subtype.ext he))
  exact h.legal hn

theorem core_inside (F : Frame κ) (x : Diagram.Data s) (i : Chain s)
    (n : ℕ) {p : Item} (hp : p ∈ Mark.Tree.nodes (core F x i)) :
    Within F.protect F.ratio.val p (.inr ((x.2 i).1,(x.2 i).2,n)) := by
  rw [core_nodes] at hp
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hp
  have hv : Within F.protect F.ratio.val ((Mark.Tree.item x) j) ((Mark.Tree.item x) (.inr i)) :=
    (Mark.Tree.item_within ..).mpr (Interior.mem.mp hj)
  exact hv

theorem clipped_legal (h : Drawn F x) (i : Chain s) (n : ℕ) :
    Legal F.protect F.ratio.val (clipped F x i n).2 := by
  refine Legal.join (legal_ring ..) (core_legal h i) ?_
  intro j k
  cases n with
  | zero => exact Fin.elim0 j
  | succ n =>
    exact Or.inr (Or.inr (core_inside F x i n (Mark.Tree.mem_nodes.mpr ⟨k,rfl⟩)))

theorem clipped_tuned (h : Drawn F x) (i : Chain s) (n : ℕ) :
    F.Tuned (clipped F x i n) := by
  refine Slot.tuned_join F ?_ (fun k => h.tuned (atIndex F x i k))
  intro j
  cases n with
  | zero => exact Fin.elim0 j
  | succ n => exact h.tuned (.inr i)

theorem clipped_nodes (F : Frame κ) (x : Diagram.Data s) (i : Chain s) (n : ℕ) :
    Mark.Tree.nodes (clipped F x i (n+1)) =
      {Sum.inr ((x.2 i).1,(x.2 i).2,n)} ∪ Mark.Tree.nodes (core F x i) := by
  rw [clipped,Mark.Tree.nodes_join,Mark.Tree.nodes_ring_succ]

theorem clipped_zero (F : Frame κ) (x : Diagram.Data s) (i : Chain s) :
    Mark.Tree.nodes (clipped F x i 0) = Mark.Tree.nodes (core F x i) := by
  rw [clipped,Mark.Tree.nodes_join,Mark.Tree.nodes_ring_zero,empty_union]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Transfer.Fragment
end
