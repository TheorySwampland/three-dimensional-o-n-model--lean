module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cluster.Merge

/-! Extract a disjoint collection of padded cells, each containing a required site, without increasing the total cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cluster

open Critical StatisticalMechanics Finset
open Stress.Fixed.Construction.Mesh.Root
open Block (width mem_move_box)
open scoped Classical

variable {s t : Finset Cell} {h : ℕ} {W : Finset Site} {a b : Cell} {x : Site}

def thick (h : ℕ) (s : Finset Cell) := ∀ a ∈ s, h ≤ a.r

theorem assemble (h : ℕ) (s : Finset Cell) (hh : thick h s) :
    ∃ t : Finset Cell, clear h t ∧ thick h t ∧ cover s ⊆ cover t ∧ cost h t ≤ cost h s := by
  by_cases hc : clear h s
  · exact ⟨s,hc,hh,Subset.rfl,le_rfl⟩
  unfold clear at hc
  push Not at hc
  obtain ⟨a,ha,b,hb,he,hn⟩ := hc
  obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp hn
  have hlt : (replace s a b h x).card < s.card := replace_card ha hb he
  have h₁ : thick h (replace s a b h x) := by
    intro c hc
    rcases mem_insert.mp hc with rfl|hr
    · exact Nat.le_add_left ..
    exact hh c (mem_erase.mp (mem_erase.mp hr).2).2
  obtain ⟨t,ht,h₂,hv,hw⟩ := assemble h (replace s a b h x) h₁
  exact ⟨t,ht,h₂,(replace_cover hx hy).trans hv,hw.trans (replace_cost ha hb he)⟩
termination_by s.card

theorem select (h : ℕ) (hs : thick h s) (hw : W ⊆ cover s) :
    ∃ t : Finset Cell, clear h t ∧ thick h t ∧ W ⊆ cover t ∧ touches t W ∧ cost h t ≤ cost h s := by
  obtain ⟨t,ht,h₂,hv,hh⟩ := assemble h s hs
  let u := t.filter (fun a => ∃ x ∈ W, x ∈ a.core)
  have hu : u ⊆ t := filter_subset ..
  refine ⟨u,fun a ha b hb => ht a (hu ha) b (hu hb),fun a ha => h₂ a (hu ha),?_,fun _ ha => (mem_filter.mp ha).2,?_⟩
  · intro x hx
    obtain ⟨a,ha,hy⟩ := mem_biUnion.mp (hv (hw hx))
    exact mem_biUnion.mpr ⟨a,mem_filter.mpr ⟨ha,x,hx,hy⟩,hy⟩
  exact (sum_le_sum_of_subset_of_nonneg hu fun _ _ _ => Nat.zero_le _).trans hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cluster
end
