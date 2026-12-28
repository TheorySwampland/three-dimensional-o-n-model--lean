module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Gas.Definition
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Choose the nonscalar terms first. The remaining scalar gas lives
on the complement of their entire exclusion neighborhood. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Gas

open Finset
open scoped Classical

variable {I A : Type*} (G : Gas I) [CommSemiring A] {s t b : Finset I}

private theorem keep (ht : t ∈ G.families s) (hb : b ⊆ t) :
    t \ b ∈ G.families (G.avoid s b) := by
  obtain ⟨hu,ha⟩ := G.mem_families.mp ht
  refine G.mem_families.mpr ⟨G.avoid_iff.mpr ⟨sdiff_subset.trans hu,?_⟩,ha.mono sdiff_subset⟩
  intro i hi j hj he
  have hm := ha i (mem_sdiff.mp hi).1 j (hb hj) he
  exact (mem_sdiff.mp hi).2 (hm.symm ▸ hj)

private theorem combine (ht : t ∈ G.families (G.avoid s b)) (hb : b ∈ G.families s) :
    t ∪ b ∈ G.families s ∧ Disjoint t b := by
  obtain ⟨hu,ha⟩ := G.mem_families.mp ht
  obtain ⟨hv,hc⟩ := G.mem_families.mp hb
  obtain ⟨hd,he⟩ := G.avoid_iff.mp hu
  exact ⟨G.mem_families.mpr ⟨union_subset hd hv,ha.union hc he⟩,he.disjoint⟩

private theorem exchange (s t b : Finset I) :
    t ∈ G.families s ∧ b ∈ t.powerset ↔
      t ∈ (G.families s).filter (b ⊆ ·) ∧ b ∈ G.families s := by
  rw [mem_filter, mem_powerset]
  refine ⟨fun h => ⟨h,?_⟩,fun h => h.1⟩
  obtain ⟨ht,hb⟩ := G.mem_families.mp h.1
  exact G.mem_families.mpr ⟨h.2.trans ht,hb.mono h.2⟩

/-- Exact splitting in any commutative semiring, before taking a
possibly signed linear pairing. -/
theorem expand (a b : I → A) (s : Finset I) :
    G.partition (fun i => b i + a i) s =
      ∑ t ∈ G.families s, (∏ i ∈ t, b i) * G.partition a (G.avoid s t) := by
  simp only [partition, prod_add b a]
  rw [sum_comm' (G.exchange s)]
  refine sum_congr rfl fun t ht => ?_
  rw [mul_sum]
  refine sum_bij' (fun u _ => u \ t) (fun v _ => v ∪ t) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro u hu
    exact G.keep (mem_filter.mp hu).1 (mem_filter.mp hu).2
  · intro v hv
    exact mem_filter.mpr ⟨(G.combine hv ht).1,subset_union_right⟩
  · intro u hu
    exact sdiff_union_of_subset (mem_filter.mp hu).2
  · intro v hv
    exact union_sdiff_cancel_right (G.combine hv ht).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Gas
