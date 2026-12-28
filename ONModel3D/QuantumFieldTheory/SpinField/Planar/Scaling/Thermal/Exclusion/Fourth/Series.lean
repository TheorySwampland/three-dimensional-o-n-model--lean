module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Fourth.Coin
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Expansion

/-! Exact expansion of the joint angular density and a prescribed
bond state. The assignment probabilities depend only on absolute
coordinates. They are averaged after the Taylor expansion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Fourth

open Finset Filter Real
open scoped Topology

namespace Coin

private def coeff (x : ℝ) (w k : Bool) : ℝ :=
  if k then (if w then -exp (-|x|) else exp (-|x|)) else forced w

private def useSlot (k : Bool) : ℝ := if k then 0 else 1

variable {S : Type} [Fintype S] [DecidableEq S]

private theorem hits {n : ℕ} (f : Fin n → S) (k : S → Bool) :
    ∏ s, (if ∃ j, f j = s then useSlot (k s) else 1) = ∏ i, useSlot (k (f i)) := by
  by_cases h : ∃ j, k (f j) = true
  · obtain ⟨j,hj⟩ := h
    have ht : ∃ i, f i = f j := ⟨j,rfl⟩
    rw [prod_eq_zero (mem_univ (f j)) (by simp [ht, hj, useSlot]),
      prod_eq_zero (mem_univ j) (by simp [hj, useSlot])]
  push Not at h
  rw [prod_eq_one (f := fun i => useSlot (k (f i))) (fun i _ => by simp [useSlot,h i])]
  refine prod_eq_one fun s _ => ?_
  split
  · next he => obtain ⟨i,rfl⟩ := he; simp [useSlot,h i]
  · rfl

private theorem assign_eq {n : ℕ} (f : Fin n → S) (x : S → ℝ) (w : S → Bool) :
    assign f x w = ∑ k : S → Bool,
      (∏ s, coeff (x s) (w s) (k s)) * ∏ i, useSlot (k (f i)) := by
  let F (s : S) (b : Bool) :=
    coeff (x s) (w s) b * (if ∃ i, f i = s then useSlot b else 1)
  calc
    _ = ∏ s, ∑ b, F s b := by
      refine prod_congr rfl fun s _ => ?_
      rw [Fintype.sum_bool]
      by_cases h : ∃ i, f i = s
      · simp [F, h, coeff, useSlot]
      · cases hw : w s <;> simp [F, h, coeff, empty, forced, hw, sub_eq_add_neg, add_comm]
    _ = _ := by
      rw [Fintype.prod_sum]
      exact sum_congr rfl fun k _ => by simp only [F, prod_mul_distrib, hits]

omit [DecidableEq S] in
theorem power (x : S → ℝ) (n : ℕ) :
    (∑ s, x s)^n = ∑ f : Fin n → S, ∏ i, x (f i) := by
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    Fintype.prod_sum (fun (_ : Fin n) (s : S) => x s)

/-- Homogeneous term before the factorial normalization. -/
def order (x : S → ℝ) (w : S → Bool) (n : ℕ) : ℝ :=
  ∑ f : Fin n → S, assign f x w * ∏ i, x (f i)

private theorem order_eq (x : S → ℝ) (w : S → Bool) (n : ℕ) :
    order x w n = ∑ k : S → Bool, (∏ s, coeff (x s) (w s) (k s)) *
      (∑ s, useSlot (k s) * x s) ^ n := by
  simp only [order, assign_eq, Finset.sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [power (fun s => useSlot (k s) * x s), Finset.mul_sum]
  exact sum_congr rfl fun f _ => by rw [mul_assoc, prod_mul_distrib]

private theorem exp_sum (x : S → ℝ) (w : S → Bool) :
    ∑ k : S → Bool, (∏ s, coeff (x s) (w s) (k s)) *
      exp (∑ s, useSlot (k s) * x s) = ∏ s, mass (x s) (w s) := by
  let F (s : S) (b : Bool) := coeff (x s) (w s) b * exp (useSlot b * x s)
  calc
    _ = ∏ s, ∑ b, F s b := by
      rw [Fintype.prod_sum]
      exact sum_congr rfl fun k _ => by rw [Real.exp_sum]; simp only [F, prod_mul_distrib]
    _ = _ := by
      refine prod_congr rfl fun s _ => ?_
      rw [Fintype.sum_bool]
      cases hw : w s <;> simp [F, mass, coeff, useSlot, forced, hw, sub_eq_add_neg, add_comm]

theorem expansion (x : S → ℝ) (w : S → Bool) :
    HasSum (fun n : ℕ => order x w n / n.factorial) (∏ s, mass (x s) (w s)) := by
  rw [← exp_sum]
  simp only [order_eq, sum_div, mul_div_assoc]
  exact hasSum_sum fun k _ => (Critical.exp_series _).mul_left _

end Coin

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Fourth
end
