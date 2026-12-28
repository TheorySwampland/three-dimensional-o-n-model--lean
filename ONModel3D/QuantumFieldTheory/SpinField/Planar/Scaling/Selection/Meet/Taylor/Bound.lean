module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Taylor.Series
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Coefficients of the normalized finite posterior, including the
test equal to the log likelihood itself. The latter will generate
the forward logarithm by integration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Taylor

open UniqueCFT.Report Finset PowerSeries

variable {Ω : Type*} [Fintype Ω] {q : Law Ω} {L X : Ω → ℝ}
    {δ t : ℝ} {m n d : ℕ}

theorem cost (n : ℕ) : 1 + ∑ i ∈ range n, (2:ℝ) * 3^i = 3^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,← add_assoc,ih,pow_succ]
    ring

theorem factorial_le (x : ℝ) (i : ℕ) : |x ^ i / i.factorial| ≤ |x|^i := by
  have hu : (1:ℝ) ≤ i.factorial := by exact_mod_cast Nat.factorial_pos _
  rw [abs_div,abs_pow,abs_of_nonneg (zero_le_one.trans hu)]
  exact div_le_self (by positivity) hu

theorem coefficient (hX : ∀ x, |X x| ≤ |L x|^d)
    (hδ : 0 < δ) (hm : moment q L m ≤ δ^m) (hn : n+d ≤ m) :
    |coeff n (series q L X)| ≤ 2 * δ^(n+d) := by
  rw [series_coeff]
  refine (q.abs_mean_le _).trans ((q.mean_mono ?_).trans (base hδ hm hn))
  intro x
  rw [abs_mul,pow_add,mul_comm (|L x|^n)]
  exact mul_le_mul (hX x) (factorial_le _ _) (abs_nonneg _) (by positivity)

theorem partition_bound (hδ : 0 < δ) (hm : moment q L m ≤ δ^m) (hn : n ≤ m) :
    |coeff n (partition q L)| ≤ 2 * δ^n := by
  simpa only [partition,Nat.add_zero] using
    coefficient (X := (1 : Ω → ℝ)) (d := 0) (n := n)
      (fun x => by simp) hδ hm hn

theorem response_bound (hX : ∀ x, |X x| ≤ |L x|^d)
    (hδ : 0 < δ) (hm : moment q L m ≤ δ^m) (hn : n+d ≤ m) :
    |coeff n (response q L X)| ≤ (2 * 3^n) * δ^(n+d) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [recursion]
    refine (abs_sub _ _).trans ((add_le_add (coefficient hX hδ hm hn)
      (abs_sum_le_sum_abs _ _)).trans ?_)
    have he : (2 * 3^n) * δ^(n+d) =
        2 * δ^(n+d) + ∑ i ∈ range n, (2 * 3^i) * (2 * δ^(n+d)) := by
      rw [← sum_mul,← cost n]
      ring
    rw [he]
    apply add_le_add le_rfl
    apply sum_le_sum
    intro i hi
    rw [mem_range] at hi
    rw [abs_mul]
    refine (mul_le_mul (ih i hi (by omega))
      (partition_bound hδ hm (show n-i ≤ m by omega)) (abs_nonneg _) (by positivity)).trans_eq ?_
    rw [mul_mul_mul_comm,← pow_add,show i+d+(n-i) = n+d by omega]
    ring

theorem scaled_bound (hX : ∀ x, |X x| ≤ |L x|^d) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hδ : 0 < δ) (hm : moment q L m ≤ δ^m) (hn : n+d ≤ m) :
    |coeff n (rescale t (response q L X))| ≤ (2 * 3^n) * δ^(n+d) := by
  rw [coeff_rescale,abs_mul,abs_pow,abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ ht.1 ht.2)).trans
    (response_bound hX hδ hm hn)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Taylor
