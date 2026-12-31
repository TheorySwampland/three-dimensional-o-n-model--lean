module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! Compare the variance on a finite group to the cost of its translations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Spread

open Finset

variable {X : Type} [AddCommGroup X] [Fintype X]

def jump (F : X → ℝ) (u : X) : ℝ := ∑ x, (F x - F (x+u))^2

theorem jump_nonneg (F : X → ℝ) (u : X) : 0 ≤ jump F u :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem jump_add (F : X → ℝ) (u v : X) :
    jump F (u+v) ≤ 2 * jump F u + 2 * jump F v := by
  have ht := Equiv.sum_comp (Equiv.addRight u) (fun y => (F y - F (y+v))^2)
  unfold jump
  rw [← ht,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  simp only [Equiv.coe_addRight,← add_assoc]
  nlinarith [sq_nonneg (F x - 2*F (x+u) + F (x+u+v))]

theorem jump_nsmul (F : X → ℝ) (u : X) (n : ℕ) :
    jump F (n • u) ≤ (n:ℝ)^2 * jump F u := by
  let D (x : X) (i : ℕ) := F (x+i • u) - F (x+(i+1) • u)
  have ht (x : X) : (F x - F (x+n • u))^2 ≤ (n:ℝ) * ∑ i ∈ range n, D x i ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := range n) (f := D x)
    have he : (∑ i ∈ range n, D x i) = F x - F (x+n • u) := by
      simpa only [D,zero_smul,add_zero] using sum_range_sub' (fun i => F (x+i • u)) n
    rw [he,card_range] at h
    exact h
  have hs (i : ℕ) : (∑ x, D x i ^ 2) = jump F u := by
    simpa only [jump,D,add_smul,one_smul,← add_assoc,Equiv.coe_addRight] using
      Equiv.sum_comp (Equiv.addRight (i • u)) (fun y => (F y - F (y+u))^2)
  refine (sum_le_sum (s := univ) fun x _ => ht x).trans_eq ?_
  rw [← mul_sum,sum_comm]
  simp only [hs,sum_const,card_range,nsmul_eq_mul]
  ring

theorem variance_of_jump (F : X → ℝ) {B : ℝ} (h : ∀ u, jump F u ≤ B) :
    (∑ x, (F x - (∑ y, F y) / Fintype.card X)^2) ≤ B := by
  have hc : 0 < (Fintype.card X : ℝ) := by positivity
  have hp (x : X) : (Fintype.card X : ℝ) * (F x - (∑ y, F y) / Fintype.card X)^2 ≤
      ∑ u, (F x - F (x+u))^2 := by
    have he : (∑ u, (F x - F (x+u))) =
        (Fintype.card X : ℝ) * (F x - (∑ y, F y) / Fintype.card X) := by
      rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
        show (∑ y, F (x+y)) = ∑ y, F y from Equiv.sum_comp (Equiv.addLeft x) F]
      field_simp
    have ht := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun u => F x - F (x+u))
    rw [he,card_univ,mul_pow,sq (Fintype.card X : ℝ),mul_assoc] at ht
    exact le_of_mul_le_mul_left ht hc
  apply le_of_mul_le_mul_left _ hc
  rw [mul_sum]
  refine (sum_le_sum fun x _ => hp x).trans ?_
  rw [sum_comm]
  exact (sum_le_sum (s := univ) fun u _ => h u).trans_eq (by
    rw [sum_const,card_univ,nsmul_eq_mul])

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Spread
end
