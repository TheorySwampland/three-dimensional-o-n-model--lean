module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Group.Tannery

/-! Uniform bounds and termwise convergence of the finite exponential sums
in continuity/cone-source.md, lines 105–113. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open Filter
open scoped Topology

variable {f : ℕ → ℕ → ℂ} {g : ℕ → ℂ} {M B t : ℝ}

private theorem norm_exp_term_le (ht : 0 ≤ t) (hb : ∀ n m, ‖f n m‖ ≤ M * B^n)
    (n m : ℕ) :
    ‖((t^n / n.factorial : ℝ) : ℂ) * f n m‖ ≤ M * ((t * B)^n / n.factorial) := by
  have hp : 0 ≤ t^n / (n.factorial : ℝ) :=
    div_nonneg (pow_nonneg ht n) (Nat.cast_nonneg _)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hp]
  refine (mul_le_mul_of_nonneg_left (hb n m) hp).trans_eq ?_
  rw [mul_left_comm, div_mul_eq_mul_div, mul_pow]

theorem norm_exp_sum_le (hM : 0 ≤ M) (hB : 0 ≤ B) (ht : 0 ≤ t)
    (hb : ∀ n m, ‖f n m‖ ≤ M * B^n) (m d : ℕ) :
    ‖∑ n ∈ Finset.range (d+1), ((t^n / n.factorial : ℝ) : ℂ) * f n m‖ ≤
      M * Real.exp (t*B) := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ => norm_exp_term_le ht hb n m).trans ?_)
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (mul_nonneg ht hB) _) hM

theorem tendsto_exp_sum (hM : 0 ≤ M) (hB : 0 ≤ B) (ht : 0 ≤ t)
    (hb : ∀ n m, ‖f n m‖ ≤ M * B^n) (hf : ∀ n, Tendsto (f n) atTop (𝓝 (g n)))
    {d : ℕ → ℕ} (hd : Tendsto d atTop atTop) :
    Tendsto (fun m => ∑ n ∈ Finset.range (d m + 1), ((t^n / n.factorial : ℝ) : ℂ) * f n m)
      atTop (𝓝 (∑' n, ((t^n / n.factorial : ℝ) : ℂ) * g n)) := by
  let u (m n : ℕ) := if n ≤ d m then ((t^n / n.factorial : ℝ) : ℂ) * f n m else 0
  have h : Tendsto (fun m => ∑' n, u m n) atTop
      (𝓝 (∑' n, ((t^n / n.factorial : ℝ) : ℂ) * g n)) := by
    refine tendsto_tsum_of_dominated_convergence (f := u)
      ((Real.summable_pow_div_factorial (t * B)).mul_left M) ?_ ?_
    · intro n
      refine ((hf n).const_mul ((t^n / n.factorial : ℝ) : ℂ)).congr' ?_
      filter_upwards [hd.eventually (eventually_ge_atTop n)] with m hm
      exact (ite_eq_left hm).symm
    · refine Eventually.of_forall fun m n => ?_
      unfold u
      by_cases hn : n ≤ d m
      · rw [ite_eq_left hn]
        exact norm_exp_term_le ht hb n m
      · rw [ite_eq_right hn, norm_zero]
        exact mul_nonneg hM (div_nonneg (pow_nonneg (mul_nonneg ht hB) n) (Nat.cast_nonneg _))
  refine h.congr' (Eventually.of_forall fun m => ?_)
  refine (tsum_eq_sum (f := u m) (s := Finset.range (d m + 1)) ?_).trans ?_
  · exact fun n hn => ite_eq_right (mt (Finset.mem_range.mpr ∘ Nat.lt_succ_of_le) hn)
  · exact Finset.sum_congr rfl fun n hn => ite_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp hn))

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
