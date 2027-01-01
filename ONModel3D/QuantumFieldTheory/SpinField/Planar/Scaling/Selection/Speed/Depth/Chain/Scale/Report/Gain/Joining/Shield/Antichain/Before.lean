module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Partial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth.Stack

/-! Before the first stop every required child has a live parent. A completed surrounding box can therefore be shrunk to the exact child block of the new test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open MeasureTheory Reference
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)

namespace Physical.TreeLaw

attribute [local instance 2000] indexDecidable stopDecidable nodeDecidable

variable {B Ω : Type} {m : ℕ} {L : Experiment.Layout m}
    {A : Finset L.Index}

variable [Fintype B] (q : Law B) (K : Rules B m) (ha : ∀ x ∈ A, ∃ z, x = Sum.inr z)
    (g : (↥A → B) → ℝ)

variable {j : ℕ} {V Y : Finset Site}
open Recovery.Layer.Band.Tree (combine child child_mem transition extent transition_merge)
open Stress.Fixed.Construction.Mesh.Root.Block (mem_tile)
open Growth (spatial)
variable {N k : ℕ}

theorem first_layer (A : Finset L.Index) : CoversLayer A 0 L.leaf := by
  rintro ⟨⟨i,y⟩,hy⟩ hi
  have he : i = 0 := (mem_filter.mp hi).2
  subst i
  exact (L.base _).mp hy

theorem child_in (y : ↥(box N)) (d : ↥(box m)) :
    child m y.val d ∈ box (combine N m) := by
  rw [← Recovery.Layer.Band.Tree.index_iff,mem_tile.mp (child_mem ..)]
  exact y.property

theorem CoversLayer.previous (h : CoversLayer A (j+1) (box N))
    (hr : ∀ i y, L.Regular i y) (hs : Stop.sites A j = ∅) :
    CoversLayer A j (box (combine N m)) := by
  intro i hi
  obtain ⟨hi,hj⟩ := mem_filter.mp hi
  have ho : Sum.inr i ∉ A := by
    intro hm
    have hu : i.val.2 ∈ Stop.sites A j := (Stop.sites_iff _).mpr ⟨i,hm,Prod.ext hj rfl⟩
    rw [hs] at hu
    exact notMem_empty _ hu
  obtain ⟨l,hl,d,hd⟩ := mother_live hi ho
  have ht : l.val.1 = j+1 := by
    rw [← L.daughter_level l d,hd]
    exact congrArg Nat.succ hj
  have hy : l.val.2 ∈ box N := h _ (mem_filter.mpr ⟨hl,ht⟩)
  have hz := child_in ⟨_,hy⟩ d
  have he := L.slot_daughter l (hr _ _) d
  rw [hd] at he
  change i.val.2 = child m l.val.2 d at he
  rw [he]
  exact hz

omit [Fintype B] in
theorem freeze_unused (hs : Stop.sites A j = ∅) (z : ↥L.nodes → B) (x : ↥V → B) :
    freeze A j z x = z := by
  funext i
  unfold freeze
  split
  next hi =>
    rw [overwrite,dite_eq_right]
    rintro ⟨hj,_⟩
    have hv : i.val.2 ∈ Stop.sites A j := (Stop.sites_iff _).mpr ⟨i,hi,Prod.ext hj rfl⟩
    rw [hs] at hv
    exact notMem_empty _ hv
  rfl

end Physical.TreeLaw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
