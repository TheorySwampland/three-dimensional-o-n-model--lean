module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Mayer.Spike
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring

/-! Submultiplicativity for the absolute support expansion. If two
terms share an object the joint weight charges that object only once. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Mayer

open Gas (difference)
open Finset
open scoped Classical

variable {I : Type*} {r : I → ℝ} (hr : ∀ i, 1 ≤ r i) (s : Finset I) (f g : Finset I → ℂ)

include hr

theorem mass_mul :
    mass r s (fun t => f t * g t) ≤ mass r s f * mass r s g := by
  let P := s.powerset ×ˢ s.powerset
  let F (p : Finset I × Finset I) := spike (p.1 ∪ p.2) (difference f p.1 * difference g p.2)
  have he (t) (ht : t ⊆ s) : f t * g t = ∑ p ∈ P, F p t := by
    unfold P
    rw [expansion f ht, expansion g ht, sum_mul_sum, sum_product]
    refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
    exact combine _ _ _ _ _
  rw [congr (f := fun t => f t * g t) (g := fun t => ∑ p ∈ P, F p t) he]
  refine (mass_sum hr s P F).trans ?_
  conv_rhs => unfold mass; rw [sum_mul_sum, ← sum_product']
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hv,hw⟩ := mem_product.mp hp
  have hu := union_subset (mem_powerset.mp hv) (mem_powerset.mp hw)
  unfold F
  rw [mass_spike hu, norm_mul]
  refine (mul_le_mul_of_nonneg_right (weight_union hr _ _)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq ?_
  ring

theorem mass_pow (n : ℕ) : mass r s (fun t => (f t)^n) ≤ mass r s f ^ n := by
  induction n with
  | zero => simp only [pow_zero, mass_const, norm_one, le_refl]
  | succ n ih =>
    simp only [pow_succ]
    exact (mass_mul hr s (fun t => (f t)^n) f).trans
      (mul_le_mul_of_nonneg_right ih (nonneg hr _ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Mayer
