module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Private

/-! Retain only the strictly interior children of a requested row.
Every retained child points back to an actual retained parent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom

open Finset
open scoped Classical
open Frontier.Letter.Physical (daughter below below_self below_closed indexDecidable stopDecidable)
open Frontier.Letter.Physical.TreeLaw (live first_live child_live nodeDecidable)
attribute [local instance 2000] indexDecidable stopDecidable nodeDecidable

variable {m r j l : ℕ} {L : Experiment.Layout m} {A : Finset L.Index}
    {i u : ↥L.nodes} {d : ↥(box m)}

inductive Active (A : Finset L.Index) (r : ℕ) : ↥L.nodes → Prop
  | first {i : ↥L.nodes} (h : Sum.inr i ∈ A) : Active A r i
  | next {i u : ↥L.nodes} {d : ↥(box m)} (hi : Active A r i)
      (hd : d.val ∈ box (m-r)) (he : daughter L i d = Sum.inr u) : Active A r u

def activeNodes (A : Finset L.Index) (r : ℕ) := univ.filter (Active A r)

theorem active_iff : i ∈ activeNodes A r ↔ Active A r i := by
  simp [activeNodes]

theorem active_live : activeNodes A r ⊆ live A := by
  intro i hi
  have hh := active_iff.mp hi
  clear hi
  induction hh with
  | first h => exact first_live h
  | next _ _ he ih => exact child_live ih he

theorem active_parent (hi : i ∈ activeNodes A r) (hn : Sum.inr i ∉ A) :
    ∃ u ∈ activeNodes A r, ∃ d : ↥(box m), d.val ∈ box (m-r) ∧ daughter L u d = Sum.inr i := by
  cases active_iff.mp hi with
  | first h => exact (hn h).elim
  | next ha hd he => exact ⟨_,active_iff.mpr ha,_,hd,he⟩

def needed (A : Finset L.Index) (r j : ℕ) :=
  ((activeNodes A r).filter fun i => i.val.1 = j).image fun i => i.val.2

def targets (A : Finset L.Index) (j : ℕ) :=
  (univ.filter fun i : ↥L.nodes => i.val.1 = j ∧ Sum.inr i ∈ A).image fun i => i.val.2

theorem targets_needed (j : ℕ) : targets A j ⊆ needed A r j := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨_,he,ha⟩ := mem_filter.mp hi
  exact mem_image.mpr ⟨i,mem_filter.mpr ⟨active_iff.mpr (.first ha),he⟩,rfl⟩

theorem finished (A : Finset L.Index) (r : ℕ) :
    ∃ n, ∀ j ≥ n, needed A r j = ∅ := by
  refine ⟨L.nodes.sup Prod.fst + 1,fun j hj => eq_empty_of_forall_notMem ?_⟩
  intro x hx
  obtain ⟨i,hi,_⟩ := mem_image.mp hx
  have he := (mem_filter.mp hi).2
  have hv : i.val.1 ≤ L.nodes.sup Prod.fst := le_sup i.property
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom
end
