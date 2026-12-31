module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Duhamel
import Mathlib.Tactic.Ring

/-! The tolerance for a moving finite stencil depends only on its finite submatrix. The enlarged envelope is allowed to depend on both test words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Perturb

open scoped RealInnerProductSpace
open Finset

variable {ι α : Type} [Fintype ι] {a b : ι → α} {W : α → α → ℝ}
    {r : ℝ} {ε : ι → ℝ}

def bound (W : α → α → ℝ) (a b : ι → α) (s t : α) :=
  W s t + (∑ i, W s (a i)) * (∑ j, W (b j) t)

def mass (W : α → α → ℝ) (a b : ι → α) :=
  1 + ∑ j, ∑ i, W (b j) (a i)

variable (hw : ∀ s t, 0 ≤ W s t)
include hw

theorem le_bound (a b : ι → α) (s t : α) : W s t ≤ bound W a b s t :=
  le_add_of_nonneg_right (mul_nonneg (sum_nonneg fun _ _ => hw _ _) (sum_nonneg fun _ _ => hw _ _))

theorem bound_nonneg (a b : ι → α) (s t : α) : 0 ≤ bound W a b s t :=
  (hw _ _).trans (le_bound hw a b s t)

theorem mass_pos (a b : ι → α) : 0 < mass W a b :=
  add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun _ _ => sum_nonneg fun _ _ => hw _ _)

theorem row_le (a b : ι → α) (j : ι) (t : α) :
    bound W a b (b j) t ≤ mass W a b * ∑ k, W (b k) t := by
  rw [bound,mass,add_mul,one_mul]
  exact add_le_add (single_le_sum (f := fun k => W (b k) t) (fun _ _ => hw _ _) (mem_univ j))
    (mul_le_mul_of_nonneg_right (single_le_sum (f := fun k => ∑ i, W (b k) (a i))
      (fun _ _ => sum_nonneg fun _ _ => hw _ _) (mem_univ j)) (sum_nonneg fun _ _ => hw _ _))

theorem contract (hr : 0 < r) (he : ∀ j, |ε j| ≤ r / mass W a b) (s t : α) :
    ∑ j, |ε j| * bound W a b (b j) t * W s (a j) ≤ bound W a b s t * r := by
  calc
    _ ≤ ∑ j, r / mass W a b * (mass W a b * ∑ k, W (b k) t) * W s (a j) := by
      refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (hw _ _)
      exact mul_le_mul (he j) (row_le hw a b j t) (bound_nonneg hw _ _ _ _)
        (div_pos hr (mass_pos hw _ _)).le
    _ = (∑ j, W s (a j)) * (∑ k, W (b k) t) * r := by
      rw [← mul_sum,← mul_assoc,div_mul_cancel₀ _ (mass_pos hw _ _).ne']
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (hw s t)) hr.le

omit hw in
theorem convolution (r : ℝ) (n : ℕ) :
    r^n + ∑ k ∈ range n, r^(k+1) * (2*r)^(n-1-k) = (2*r)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ',Nat.add_sub_cancel,Nat.sub_zero]
    have he : ∑ k ∈ range n, r^(k+1+1) * (2*r)^(n-(k+1)) =
        (∑ k ∈ range n, r^(k+1) * (2*r)^(n-1-k)) * r := by
      rw [sum_mul]
      refine sum_congr rfl fun k _ => ?_
      rw [show n-(k+1) = n-1-k by omega,pow_succ r (k+1),mul_right_comm]
    rw [he,pow_succ r n,pow_succ (2*r) n,← ih]
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Perturb
end
