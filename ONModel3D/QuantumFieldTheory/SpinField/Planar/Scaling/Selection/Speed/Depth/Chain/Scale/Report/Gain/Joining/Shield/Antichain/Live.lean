module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Stops

/-! Track the nodes whose letters are still needed. Once a node is
read at a stop, no higher node that uses it belongs to this set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open MeasureTheory Reference
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)

namespace Physical.TreeLaw

attribute [local instance 2000] indexDecidable stopDecidable

variable {B Ω : Type} {m : ℕ} {L : Experiment.Layout m}
    {A : Finset L.Index}

def live (A : Finset L.Index) : Finset ↥L.nodes :=
  univ.filter fun i => ∃ x ∈ A, Sum.inr i ∈ below L x

theorem live_iff (A : Finset L.Index) (i : ↥L.nodes) :
    i ∈ live A ↔ ∃ x ∈ A, Sum.inr i ∈ below L x := by
  simp [live]

theorem first_live {i : ↥L.nodes} (hi : Sum.inr i ∈ A) : i ∈ live A :=
  (live_iff A i).mpr ⟨_,hi,below_self ..⟩

theorem child_live {i j : ↥L.nodes} {d : ↥(box m)}
    (hi : i ∈ live A) (he : daughter L i d = Sum.inr j) : j ∈ live A := by
  obtain ⟨x,hx,ht⟩ := (live_iff _ _).mp hi
  exact (live_iff _ _).mpr ⟨x,hx,he ▸ below_closed L x i ht d⟩

theorem child_off (hd : (A : Set L.Index).Pairwise fun i j =>
    Disjoint (below L i) (below L j)) {i : ↥L.nodes}
    (hi : i ∈ live A) (d : ↥(box m)) : daughter L i d ∉ A := by
  obtain ⟨x,hx,ht⟩ := (live_iff _ _).mp hi
  have hu : Descends L x (.inr i) := (mem_filter.mp ht).2
  have hn : x ≠ daughter L i d := by
    have hh := hu.bound
    have := daughter_level (L := L) i d
    intro he
    rw [he] at hh
    omega
  intro hy
  exact disjoint_left.mp (hd hx hy hn) (below_closed _ _ i ht d) (below_self ..)

private theorem along {x y : L.Index} (h : Descends L x y) (hne : y ≠ x) :
    ∃ (i : ↥L.nodes) (d : ↥(box m)), daughter L i d = y ∧ Sum.inr i ∈ below L x := by
  cases h with
  | first => exact (hne rfl).elim
  | @step i d h => exact ⟨i,d,rfl,mem_filter.mpr ⟨mem_univ _,h⟩⟩

theorem mother_live {i : ↥L.nodes} (hi : i ∈ live A) (ho : Sum.inr i ∉ A) :
    ∃ j ∈ live A, ∃ d, daughter L j d = Sum.inr i := by
  obtain ⟨x,hx,ht⟩ := (live_iff _ _).mp hi
  obtain ⟨j,d,hj,hh⟩ := along (L := L) (x := x) (y := .inr i)
    (mem_filter.mp ht).2 (ne_of_mem_of_not_mem hx ho).symm
  exact ⟨j,(live_iff _ _).mpr ⟨x,hx,hh⟩,d,hj⟩

end Physical.TreeLaw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
