module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Charge.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Travel.Definition

/-! Uniform two-group bounds on site moments at a common magnetic
unit. The same bound applies to the two finite tuples in the split
comparison, even when several occurrences have a common site. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Active

open Collision (State siteMoment)
open NonGaussian Bridge.Arm

variable {ν : State} {C : ℝ} {k : ℕ}

theorem scaled_siteMoment_nonneg (hν : Active ν)
    (t : ℝ) (P N : List Site) :
    0 ≤ t ^ (P.length + N.length) * (siteMoment ν P N).re := by
  by_cases hl : P.length = N.length
  · rw [hl, pow_add]
    exact mul_nonneg (mul_self_nonneg _) (hν.siteMoment_nonneg _ _)
  rw [hν.siteMoment_unbalanced hl, Complex.zero_re, mul_zero]

/-- Uniform two-group bound for lists, including the empty word and
unbalanced words. There is one factor of t for each label. -/
theorem scaled_siteMoment_le (hν : Active ν)
    (t : ℝ) (P N : List Site) (hC : 0 ≤ C)
    (h : ∀ x ∈ P, ∀ y ∈ N, t ^ 2 * twoPoint ν (x - y) ≤ C) :
    t ^ (P.length + N.length) * (siteMoment ν P N).re ≤
      (P.length.factorial : ℝ) * C ^ P.length := by
  by_cases hl : N.length = P.length
  · rw [hl, ← two_mul, pow_mul]
    induction P generalizing N with
    | nil =>
      have hn : N = [] := List.length_eq_zero_iff.mp hl
      simp [hn, siteMoment]
    | cons a P ih =>
      rw [List.length_cons] at hl ⊢
      refine (mul_le_mul_of_nonneg_left (hν.siteMoment_remove a P N)
        (pow_nonneg (sq_nonneg t) (P.length + 1))).trans ?_
      rw [← List.sum_map_mul_left]
      let D := C * ((P.length.factorial : ℝ) * C ^ P.length)
      refine le_trans (legSum_mono (L := N) (g := fun _ => D) ?_) ?_
      · intro b hb
        have hn : (N.erase b).length = P.length := by
          rw [List.length_erase_of_mem hb, hl, Nat.add_sub_cancel]
        have hi := ih (N.erase b) (fun x hx y hy =>
          h x (List.mem_cons_of_mem _ hx) y (List.erase_subset hy)) hn
        rw [pow_succ', mul_mul_mul_comm]
        exact mul_le_mul (h a List.mem_cons_self b hb) hi
          (mul_nonneg (pow_nonneg (sq_nonneg _) _) (hν.siteMoment_nonneg _ _)) hC
      · rw [legSum_const, hl, Nat.factorial_succ, Nat.cast_mul, pow_succ]
        unfold D
        exact le_of_eq (by ring)
  rw [hν.siteMoment_unbalanced (Ne.symm hl), Complex.zero_re, mul_zero]
  positivity

open Collision.Split (sites)

theorem sites_nonneg (hν : Active ν) (t : ℝ)
    (u v : Fin k → Site) : 0 ≤ sites ν t u v := by
  simpa only [List.length_ofFn, sites] using
    hν.scaled_siteMoment_nonneg t (List.ofFn u) (List.ofFn v)

theorem sites_le (hν : Active ν) (t : ℝ) (u v : Fin k → Site)
    (hC : 0 ≤ C) (h : ∀ i j, t ^ 2 * twoPoint ν (u i - v j) ≤ C) :
    sites ν t u v ≤ (k.factorial : ℝ) * C ^ k := by
  have hb : ∀ x ∈ List.ofFn u, ∀ y ∈ List.ofFn v, t ^ 2 * twoPoint ν (x - y) ≤ C := by
    intro x hx y hy
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy
    exact h i j
  simpa only [List.length_ofFn, sites] using
    hν.scaled_siteMoment_le t (List.ofFn u) (List.ofFn v) hC hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Active
