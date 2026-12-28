module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Gas.Connected
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Gas.Expansion
public import Mathlib.Algebra.Module.BigOperators

/-! Integrate out the scalar gas before grouping the remaining
objects into new components. Only admissible products are evaluated,
so the values of the retained terms may live in a vector space. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Gas

open Finset Real
open scoped Classical

variable {I E : Type*} [AddCommMonoid E] [Module ℝ E] (G : Gas I)

/-- Reorder the expansion by its surviving set of nonscalar objects. -/
theorem collect (a : I → ℝ) (B : Finset I → E) (s : Finset I) :
    (∑ t ∈ G.families s, ∑ b ∈ t.powerset, (∏ i ∈ t \ b, a i) • B b) =
      ∑ b ∈ G.families s, (G.partition a (G.avoid s b)) • B b := by
  rw [sum_comm' (G.exchange s)]
  refine sum_congr rfl fun b hb => ?_
  rw [partition, sum_smul]
  refine sum_bij' (fun t _ => t \ b) (fun v _ => v ∪ b) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro t ht
    exact G.keep (mem_filter.mp ht).1 (mem_filter.mp ht).2
  · intro v hv
    exact mem_filter.mpr ⟨(G.combine hv hb).1,subset_union_right⟩
  · intro t ht
    exact sdiff_union_of_subset (mem_filter.mp ht).2
  · intro v hv
    exact union_sdiff_cancel_right (G.combine hv hb).2

variable {G} {a w : I → ℝ} {s : Finset I}

/-- The only extra supports at the next scale are connected sets
of scalar objects meeting the surviving family. -/
theorem Small.extract (h : G.Small a w s) (U B : Finset I → E)
    (he : ∀ t ∈ G.families s, U t = ∑ b ∈ t.powerset, (∏ i ∈ t \ b, a i) • B b) :
    (∑ t ∈ G.families s, U t) = exp (G.pressure a s) •
      ∑ b ∈ G.families s, ∑ q ∈ (G.marked s b).powerset, (∏ f ∈ q, G.adjustment a f) • B b := by
  rw [sum_congr rfl he, G.collect, smul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [h.scalar b, mul_smul, sum_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Gas
