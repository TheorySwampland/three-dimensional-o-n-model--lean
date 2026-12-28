module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Gas.Definition
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Independent components of the exclusion graph factor exactly. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Gas

open Finset
open scoped Classical

variable {I A : Type*} {G : Gas I} [CommSemiring A] {s t u v : Finset I}

theorem Apart.restrict (h : G.Apart s t) (hu : u ⊆ s) (hv : v ⊆ t) : G.Apart u v :=
  fun _ hi _ hj => h _ (hu hi) _ (hv hj)

theorem Apart.factor (h : G.Apart s t) (a : I → A) :
    G.partition a (s ∪ t) = G.partition a s * G.partition a t := by
  rw [partition, partition, partition, sum_mul_sum, ← sum_product']
  symm
  refine sum_bij' (fun p _ => p.1 ∪ p.2) (fun q _ => (q ∩ s,q ∩ t)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hs,ht⟩ := mem_product.mp hp
    obtain ⟨hx,hu⟩ := G.mem_families.mp hs
    obtain ⟨hy,hv⟩ := G.mem_families.mp ht
    exact G.mem_families.mpr ⟨union_subset_union hx hy, hu.union hv (h.restrict hx hy)⟩
  · intro q hq
    have hu := (G.mem_families.mp hq).2
    exact mem_product.mpr ⟨G.mem_families.mpr ⟨inter_subset_right, hu.mono inter_subset_left⟩,
      G.mem_families.mpr ⟨inter_subset_right, hu.mono inter_subset_left⟩⟩
  · rintro ⟨x,y⟩ hp
    obtain ⟨hs,ht⟩ := mem_product.mp hp
    have hx := (G.mem_families.mp hs).1
    have hy := (G.mem_families.mp ht).1
    have hd := disjoint_left.mp h.disjoint
    apply Prod.ext <;> ext i <;> simp only [mem_inter, mem_union]
    · exact ⟨fun h => h.1.resolve_right fun he => hd h.2 (hy he),fun h => ⟨.inl h,hx h⟩⟩
    · exact ⟨fun h => h.1.resolve_left fun he => hd (hx he) h.2,fun h => ⟨.inr h,hy h⟩⟩
  · intro q hq
    have hq' := (G.mem_families.mp hq).1
    change q ∩ s ∪ q ∩ t = q
    rw [← inter_union_distrib_left, inter_eq_left.mpr hq']
  · intro p hp
    obtain ⟨hs,ht⟩ := mem_product.mp hp
    exact (prod_union (h.restrict (G.mem_families.mp hs).1 (G.mem_families.mp ht).1).disjoint).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Gas
