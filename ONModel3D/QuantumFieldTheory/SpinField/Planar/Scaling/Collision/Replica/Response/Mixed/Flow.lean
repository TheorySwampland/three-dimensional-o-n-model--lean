module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response.Definition
import Mathlib.Analysis.Calculus.Deriv.Add

/-! Appending extra legs to the nonnegative table preserves the radial
inequality for the sum of the two tables. Edge moves respect appending
exactly. A stop may pair with one of the extra legs, which contributes
a nonnegative remainder. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response

open NonGaussian.Bridge StatisticalMechanics.PhaseDiagram
open Endpoint.Fold.Step (move pair terms)

variable {I E : Type} [Fintype E] [DecidableEq I]

private theorem terms_mixed (g : Graph I E) (p : XY.Charge I) (l X : List I) (a : I)
    (F H : XY.Charge I → List I → ℝ) (hn : ∀ m, 0 ≤ H p m) :
    terms g p l a (fun q m => F q m + H q (m ++ X)) ≤
      terms g p l a F + terms g p (l ++ X) a H := by
  unfold terms
  rw [add_add_add_comm ((l.count a : ℝ) * F p (l.erase a))]
  refine add_le_add ?_ ?_
  · rw [mul_add,List.count_append,Nat.cast_add,add_mul]
    refine add_le_add le_rfl ?_
    by_cases ha : a ∈ l
    · rw [List.erase_append_left X ha]
      exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (hn _))
    · rw [List.count_eq_zero_of_not_mem ha,Nat.cast_zero,zero_mul,zero_mul,zero_add]
      exact mul_nonneg (Nat.cast_nonneg _) (hn _)
  · rw [← Finset.sum_add_distrib]
    refine le_of_eq (Finset.sum_congr rfl fun e _ => ?_)
    simp only [pair,move,List.cons_append]
    ring

/-- Keep the first flow unchanged, and append an arbitrary fixed list to
the second flow. Only the second flow needs a sign hypothesis. -/
theorem Propagates.mixed {g : Graph I E} {F H : Flow I}
    (hF : Propagates g F) (hH : Propagates g H)
    (hn : ∀ r, 0 ≤ r → r ≤ 1 → ∀ p m, 0 ≤ H r p m) (X : List I) :
    Propagates g (fun r p l => F r p l + H r p (l ++ X)) where
  bounded l := by
    obtain ⟨C,hC,h⟩ := hF.bounded l
    exact ⟨C,hC,fun r hr h₁ p => le_add_of_le_of_nonneg (h r hr h₁ p) (hn r hr h₁ _ _)⟩
  zero r p a l := by rw [List.cons_append,hF.zero,hH.zero,add_zero]
  growth r p a l t := by
    obtain ⟨d,hd,hd'⟩ := hF.growth r p a l t
    obtain ⟨e,he,he'⟩ := hH.growth r p a (l ++ X) t
    refine ⟨d + e,HasDerivAt.add hd he,fun hr h₁ => ?_⟩
    have ht : 0 ≤ t := by simpa using hr a
    refine le_trans ?_ (add_le_add (hd' hr h₁) (he' hr h₁))
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (terms_mixed g p l X a _ _ (hn _ hr h₁ p)) ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response
