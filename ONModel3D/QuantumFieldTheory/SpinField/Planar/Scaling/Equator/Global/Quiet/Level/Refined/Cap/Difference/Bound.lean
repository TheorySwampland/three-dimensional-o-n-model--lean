module

public import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Bounds on finite differences and on the error of replacing data on a short progression. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Difference


open Set fwdDiff_aux
open scoped fwdDiff

variable {E : Type*} [NormedAddCommGroup E] {x y : ℕ → E}
    {n k m : ℕ} {A B : ℝ}

theorem norm (x : ℕ → E) (m k : ℕ) (h : ∀ i ∈ Icc m (m+k), ‖x i‖ ≤ B) :
    ‖(fwdDiff (1:ℕ))^[k] x m‖ ≤ 2^k*B := by
  induction k generalizing m with
  | zero => simpa using h m (by simp)
  | succ k ih =>
    rw [Function.iterate_succ_apply',fwdDiff,pow_succ',mul_assoc,two_mul]
    refine (norm_sub_le _ _).trans (add_le_add (ih _ ?_) (ih _ ?_))
    · intro i hi
      exact h _ ⟨Nat.le_trans (Nat.le_succ _) hi.1,by obtain ⟨_,_⟩ := hi; omega⟩
    intro i hi
    exact h _ ⟨hi.1,Nat.le.step hi.2⟩

theorem error (x y : ℕ → E) (m k : ℕ)
    (h : ∀ i ∈ Icc m (m+k), ‖x i - y i‖ ≤ B) :
    ‖(fwdDiff (1:ℕ))^[k] x m - (fwdDiff (1:ℕ))^[k] y m‖ ≤ 2^k*B := by
  have he : (fwdDiff (1:ℕ))^[k] (x-y) = (fwdDiff (1:ℕ))^[k] x - (fwdDiff (1:ℕ))^[k] y := by
    simpa only [coe_fwdDiffₗ_pow] using map_sub (fwdDiffₗ ℕ E 1 ^ k) x y
  simpa only [he,Pi.sub_apply] using norm (x-y) m k h

theorem replacement (x y : ℕ → E) (h : ∀ i ≤ 4*n, ‖x i - y i‖ ≤ B)
    (hy : (fwdDiff (1:ℕ))^[n] y = 0) (hi : n ≤ k) (hk : m+k ≤ 4*n) :
    ‖(fwdDiff (1:ℕ))^[k] x m‖ ≤ 2^k*B := by
  have hz : (fwdDiff (1:ℕ))^[k] y = 0 := by
    have e : ∀ a : ℕ, (fwdDiff (1:ℕ))^[a] (0 : ℕ → E) = 0 := by
      intro a
      rw [← coe_fwdDiffₗ_pow,map_zero]
    rw [← Nat.sub_add_cancel hi,Function.iterate_add_apply,hy,e]
  have hh := error x y m k (fun i hi => h i (hi.2.trans hk))
  simpa only [hz,Pi.zero_apply,sub_zero] using hh

theorem recover (x : ℕ → E) (h : ∀ k ≤ n, ‖(fwdDiff (1:ℕ))^[k] x 0‖ ≤ B) :
    ‖x n‖ ≤ 2^n*B := by
  have he := shift_eq_sum_fwdDiff_iter 1 x n 0
  simp only [smul_eq_mul,mul_one,zero_add] at he
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  have ht : (∑ k ∈ Finset.range (n+1), (n.choose k : ℝ)*B) = 2^n*B := by
    rw [← Finset.sum_mul,← Nat.cast_sum,Nat.sum_range_choose]
    push_cast
    rfl
  rw [← ht]
  exact Finset.sum_le_sum fun k hk => (norm_nsmul_le).trans
    (mul_le_mul_of_nonneg_left (h k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Difference
end
