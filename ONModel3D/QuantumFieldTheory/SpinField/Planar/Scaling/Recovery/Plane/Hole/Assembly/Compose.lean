module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Assembly.Splice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Project
import Mathlib.Tactic.Ring

/-! Disjoint conditional resampling acts by one rank-one block on each
outside record. Both orders of resampling use the same product amplitude. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Assembly

open Finset UniqueCFT.Entropy Project
open Scaling.Equator.Loop.Time.Light.Wave (rest)

variable {α : Type} [DecidableEq α] {D s t : Finset α} {u v : Pattern D → ℝ}

def Fixed (s : Finset α) (u : Pattern D → ℝ) : Prop :=
  ∀ ⦃p q⦄, rest s p = rest s q → u p = u q

theorem glue_sum {R : Type} [AddCommMonoid R] (hd : Disjoint s t)
    (p q : Pattern D) (f : Pattern D → R) :
    (∑ r : Pattern D, if rest s p = rest s r ∧ rest t r = rest t q then f r else 0) =
      if rest (s ∪ t) p = rest (s ∪ t) q then f (splice s p q) else 0 := by
  rw [sum_eq_single (splice s p q)]
  · by_cases h : rest (s ∪ t) p = rest (s ∪ t) q
    · rw [ite_eq_left ⟨initial s p q, finish h⟩, ite_eq_left h]
    · rw [ite_eq_right h]
      exact ite_eq_right fun hr => h (joined hr.1 hr.2)
  · exact fun r _ hr => ite_eq_right fun h => hr (unique hd h.1 h.2)
  · exact fun h => (h (mem_univ _)).elim

theorem multiply (hd : Disjoint s t) (hu : Fixed t u) (hv : Fixed s v) :
    T D s u * T D t v = T D (s ∪ t) (fun p => u p * v p) := by
  rw [T,T,T,← map_mul]
  congr 1
  ext p q
  rw [Matrix.mul_apply, entries_apply]
  calc
    _ = ∑ r : Pattern D, if rest s p = rest s r ∧ rest t r = rest t q
        then ((u p * u r : ℝ) : ℂ) * ((v r * v q : ℝ) : ℂ) else 0 := by
      refine sum_congr rfl fun r _ => ?_
      by_cases h : rest s p = rest s r <;> by_cases k : rest t r = rest t q <;>
        simp [entries_apply,h,k]
    _ = _ := by
      rw [glue_sum hd]
      split
      · next h =>
        rw [hu (finish h), ← hv (initial s p q)]
        push_cast
        ring
      · rfl

theorem row_eq (hs : s ⊆ D) (u : Pattern D → ℝ) (x : Pattern (D \ s)) :
    (∑ p : Pattern D, if rest s p = x then u p ^ 2 else 0) =
      ∑ y : Pattern s, u ((divide hs).symm (x,y)) ^ 2 := by
  rw [← (divide hs).symm.sum_comp, Fintype.sum_prod_type_right]
  exact sum_congr rfl fun y _ => by simp [divide_rest]

theorem normal_product (hs : s ⊆ D) (ht : t ⊆ D) (hd : Disjoint s t)
    (hu : Fixed t u) (hn : Normalized D s u) (hm : Normalized D t v) :
    Normalized D (s ∪ t) (fun p => u p * v p) := by
  intro x
  let p := (divide (union_subset hs ht)).symm (x,fun _ => false)
  have hx : rest (s ∪ t) p = x := divide_rest _ _ _
  rw [← hx, ← hn (rest s p)]
  symm
  calc
    _ = ∑ r : Pattern D, ∑ q : Pattern D,
        if rest s p = rest s r ∧ rest t r = rest t q then (u r * v q)^2 else 0 := by
      apply sum_congr rfl
      intro r _
      by_cases h : rest s p = rest s r
      · rw [ite_eq_left h.symm]
        conv_lhs => rw [← mul_one (u r ^ 2), ← hm (rest t r), mul_sum]
        refine sum_congr rfl fun q _ => ?_
        simp [h, eq_comm (a := rest t q), mul_pow, mul_ite]
      · simp [h, Ne.symm h]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro q _
      rw [glue_sum hd]
      by_cases h : rest (s ∪ t) p = rest (s ∪ t) q
      · rw [ite_eq_left h, ite_eq_left h.symm, hu (finish h)]
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Assembly
end
