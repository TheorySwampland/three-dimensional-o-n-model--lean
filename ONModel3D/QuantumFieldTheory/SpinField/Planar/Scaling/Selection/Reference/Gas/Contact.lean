module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Gas.Definition
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A local inequality on scalar activities. Its cost includes
self-exclusion, so deleting a single object leaves room for the
strict estimate at the remaining sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Gas

open Finset Real
open scoped Classical

variable {I 𝕜 : Type*} (G : Gas I) [NormedField 𝕜]

def contact (s : Finset I) (i : I) := s.filter (G.clash i)

theorem removed (s : Finset I) (i : I) : s \ G.avoid s {i} = G.contact s i := by
  ext j
  simp only [avoid, contact, mem_sdiff, mem_filter, mem_singleton, forall_eq, not_and, not_not]
  exact ⟨fun h => ⟨h.1,G.symm (h.2 h.1)⟩,fun h => ⟨h.1,fun _ => G.symm h.2⟩⟩

structure Small (a : I → 𝕜) (w : I → ℝ) (s : Finset I) : Prop where
  nonneg : ∀ i ∈ s, 0 ≤ w i
  local_bound : ∀ i ∈ s, ‖a i‖ * exp (∑ j ∈ G.contact s i, w j) ≤ w i

variable {G} {a : I → 𝕜} {w : I → ℝ} {s t : Finset I} {i : I}

theorem Small.restrict (h : G.Small a w s) (ht : t ⊆ s) : G.Small a w t := by
  refine ⟨fun _ hi => h.nonneg _ (ht hi),fun i hi => le_trans ?_ (h.local_bound i (ht hi))⟩
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (norm_nonneg _)
  exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ ht)
    (fun j hj _ => h.nonneg j (mem_filter.mp hj).1)

theorem Small.cost (h : G.Small a w (insert i s)) (hi : i ∉ s) :
    ‖a i‖ * exp (w i + ∑ j ∈ s \ G.avoid s {i}, w j) ≤ w i := by
  rw [G.removed]
  have he : G.contact (insert i s) i = insert i (G.contact s i) := by
    simp [contact,filter_insert,G.self]
  have hb := h.local_bound i (mem_insert_self _ _)
  have hn : i ∉ G.contact s i := fun hj => hi (mem_filter.mp hj).1
  rwa [he, sum_insert hn] at hb

theorem Small.change (h : G.Small a w (insert i s)) (hi : i ∉ s)
    (hp : ‖G.partition a (G.avoid s {i})‖ ≤
      exp (∑ j ∈ s \ G.avoid s {i}, w j) * ‖G.partition a s‖) :
    exp (w i) * ‖a i * G.partition a (G.avoid s {i})‖ ≤ w i * ‖G.partition a s‖ := by
  rw [norm_mul, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_left hp (mul_nonneg (exp_pos _).le (norm_nonneg _))).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h.cost hi) (norm_nonneg _))
  rw [exp_add]
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Gas
