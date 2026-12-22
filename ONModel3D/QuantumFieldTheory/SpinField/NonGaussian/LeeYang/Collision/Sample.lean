module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Bound
public import Mathlib.Algebra.Polynomial.BigOperators

/-! Ordered sampling without replacement from the squared reciprocal roots. Removing a single outcome tracks its contribution at the next draw, including the multiplicity of its possible positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Collision

open Polynomial Filter
open scoped Topology
variable {I : Type} [DecidableEq I] {w : I → ℝ} {S : Finset I} {i : I} {k n : ℕ}

def series (w : I → ℝ) (S : Finset I) := ∏ i ∈ S, (1 + C (w i)*X)
def draw (w : I → ℝ) (S : Finset I) (n : ℕ) := (n.factorial:ℝ) * (series w S).coeff n
def mass (w : I → ℝ) (S : Finset I) := ∑ i ∈ S, w i
def square (w : I → ℝ) (S : Finset I) := ∑ i ∈ S, (w i)^2

omit [DecidableEq I] in
theorem draw_zero (w : I → ℝ) (S : Finset I) : draw w S 0 = 1 := by
  simp [draw,coeff_zero_eq_eval_zero,series,eval_prod]

theorem succ (w : I → ℝ) (S : Finset I) (n : ℕ) :
    draw w S (n+1) = ∑ i ∈ S, w i * draw w (S.erase i) n := by
  have he : draw w S (n+1) = n.factorial * (derivative (series w S)).coeff n := by
    rw [draw,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,coeff_derivative]
    ring
  rw [he,series,derivative_prod_finset,finsetSum_coeff,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [derivative_add,derivative_one,derivative_C_mul,derivative_X,mul_one,
    zero_add,coeff_mul_C,draw,series]
  ring

theorem one (w : I → ℝ) (S : Finset I) : draw w S 1 = mass w S := by
  rw [succ]
  simp [draw_zero,mass]

theorem remove (hi : i ∈ S) (w : I → ℝ) (n : ℕ) :
    draw w S (n+1) = draw w (S.erase i) (n+1) + ((n:ℝ)+1)*w i*draw w (S.erase i) n := by
  have he : series w S = series w (S.erase i) + C (w i)*(series w (S.erase i)*X) := by
    unfold series
    rw [← Finset.mul_prod_erase S (fun i => 1+C (w i)*X) hi]
    ring
  rw [draw,he,coeff_add,coeff_C_mul,coeff_mul_X,draw,draw,Nat.factorial_succ,
    Nat.cast_mul,Nat.cast_succ]
  ring

theorem draw_nonneg (hw : 0 ≤ w) (n : ℕ) : 0 ≤ draw w S n := by
  induction n generalizing S with
  | zero => rw [draw_zero]; exact zero_le_one
  | succ n ih =>
    rw [succ]
    exact Finset.sum_nonneg fun _ _ => mul_nonneg (hw _) ih

omit [DecidableEq I] in
theorem mass_nonneg (hw : 0 ≤ w) (S : Finset I) : 0 ≤ mass w S :=
  Finset.sum_nonneg fun _ _ => hw _

omit [DecidableEq I] in
theorem square_nonneg (w : I → ℝ) (S : Finset I) : 0 ≤ square w S :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem erase_le (hw : 0 ≤ w) (hi : i ∈ S) (n : ℕ) :
    draw w (S.erase i) n ≤ draw w S n := by
  cases n with
  | zero => simp [draw_zero]
  | succ m =>
    rw [remove hi w m]
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by positivity) (hw _)) (draw_nonneg hw _))

theorem step_le (hw : 0 ≤ w) (S : Finset I) (n : ℕ) :
    draw w S (n+1) ≤ mass w S * draw w S n := by
  rw [succ,mass,Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (erase_le hw hi n) (hw i)

theorem draw_le (hw : 0 ≤ w) (S : Finset I) (n : ℕ) :
    draw w S n ≤ mass w S^n := by
  induction n with
  | zero => rw [draw_zero,pow_zero]
  | succ n ih =>
    rw [pow_succ']
    exact (step_le hw _ _).trans (mul_le_mul_of_nonneg_left ih (mass_nonneg hw S))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Collision
end
