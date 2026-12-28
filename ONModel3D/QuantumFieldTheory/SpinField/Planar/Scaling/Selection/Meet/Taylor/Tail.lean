module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Taylor.Bound
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exponential remainders on the whole real line. The estimate
charges the true likelihood and the original law, without imposing
a uniform bound on the likelihood or its reciprocal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Taylor

open UniqueCFT.Report Finset

theorem exponential (x : ℝ) (n : ℕ) :
    |Real.exp x - ∑ i ∈ range (n+1), x^i / i.factorial| ≤
      (n+2:ℝ) * ((1+Real.exp x) * |x|^(n+1)) := by
  have hx := Real.exp_pos x
  by_cases h : |x| ≤ 1
  · have hfac : (1:ℝ) ≤ (n+1).factorial := by exact_mod_cast Nat.factorial_pos _
    have hn : (1:ℝ) ≤ (n+1:ℕ) := by exact_mod_cast Nat.succ_pos n
    have hu : (1:ℝ) ≤ ((n+1).factorial:ℝ) * (n+1:ℕ) := one_le_mul_of_one_le_of_one_le hfac hn
    refine (Real.exp_bound h (Nat.succ_pos n)).trans ?_
    rw [mul_comm (|x|^(n+1)),← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    refine (div_le_self (by positivity) hu).trans ?_
    push_cast
    linarith only [hx,mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hx.le]
  have h₁ := le_of_not_ge h
  have hs : |∑ i ∈ range (n+1), x^i / i.factorial| ≤ (n+1:ℝ) * |x|^(n+1) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i hi =>
      (factorial_le x i).trans (pow_le_pow_right₀ h₁ (mem_range.mp hi).le)).trans_eq ?_)
    rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  refine (abs_sub _ _).trans ((add_le_add (le_of_eq (abs_of_pos hx)) hs).trans ?_)
  have hv := le_mul_of_one_le_right hx.le (one_le_pow₀ h₁ (n := n+1))
  have hu : 0 ≤ (n+1:ℝ) * Real.exp x * |x|^(n+1) := by positivity
  linarith only [hv,hu,pow_nonneg (abs_nonneg x) (n+1)]

variable {Ω : Type*} [Fintype Ω] {q : Law Ω} {L X : Ω → ℝ} {δ t : ℝ} {m n d : ℕ}

theorem tail_bound (hX : ∀ x, |X x| ≤ |L x|^d) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hδ : 0 < δ) (hm : moment q L m ≤ δ^m) (hn : n+1+d ≤ m) :
    |tail q L X t n| ≤ (n+2:ℝ) * ((3 + normal q L t) * δ^(n+1+d)) := by
  rw [tail_eq]
  refine (q.abs_mean_le _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (tilted ht hδ hm hn) (by positivity)))
  rw [← q.mean_const_mul]
  refine q.mean_mono fun x => ?_
  rw [abs_mul]
  refine (mul_le_mul (hX x) (exponential (t*L x) n) (abs_nonneg _) (by positivity)).trans ?_
  have hu : |t*L x| ≤ |L x| := by
    rw [abs_mul,abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (abs_nonneg _) ht.2
  rw [pow_add _ (n+1) d]
  calc
    _ = (n+2:ℝ) * ((1 + Real.exp (t*L x)) * (|t*L x|^(n+1) * |L x|^d)) := by ring
    _ ≤ _ := by
      gcongr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Taylor
