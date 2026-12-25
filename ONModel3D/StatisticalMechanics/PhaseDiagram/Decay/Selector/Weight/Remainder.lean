module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Tactic

/-! The remainder of the exponential series at an imaginary number, for lemma five of
decay-vanish.md, section five. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Weight

open Finset Complex

/-- The remainder after `n` terms. -/
def remainder (n : ℕ) (z : ℂ) : ℂ := exp z - ∑ m ∈ range n, z ^ m / m.factorial

theorem hasDerivAt_remainder (n : ℕ) (z : ℂ) :
    HasDerivAt (remainder (n + 1)) (remainder n z) z := by
  have h1 : HasDerivAt (fun z : ℂ => ∑ m ∈ range (n + 1), z ^ m / m.factorial)
      (∑ m ∈ range n, z ^ m / m.factorial) z := by
    have h2 : (fun z : ℂ => ∑ m ∈ range (n + 1), z ^ m / m.factorial) =
        fun z : ℂ => ∑ m ∈ range n, z ^ (m + 1) / (m + 1).factorial + 1 := by
      funext z
      rw [sum_range_succ']
      simp
    rw [h2]
    refine (HasDerivAt.fun_sum fun m _ => ?_).add_const 1
    refine ((hasDerivAt_pow (m + 1) z).div_const _).congr_deriv ?_
    rw [Nat.factorial_succ]
    have : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
    have h3 : (m + 1 : ℂ) ≠ 0 := by exact_mod_cast m.succ_ne_zero
    push_cast
    field_simp
  exact (hasDerivAt_exp z).sub h1

theorem remainder_nonneg_le (n : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    ‖remainder n (y * I)‖ ≤ y ^ n / n.factorial := by
  induction n generalizing y with
  | zero => simp [remainder, norm_exp_ofReal_mul_I]
  | succ n ih =>
    have hd (x : ℝ) : HasDerivAt (fun x : ℝ => remainder (n + 1) (x * I))
        (remainder n (x * I) * I) x := by
      have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) * I) (1 * I) x :=
        (ofRealCLM.hasDerivAt (x := x)).mul_const I
      have h2 := (hasDerivAt_remainder n (x * I)).comp x h1
      rw [one_mul] at h2
      exact h2
    have hB (x : ℝ) : HasDerivAt (fun x : ℝ => x ^ (n + 1) / (n + 1).factorial)
        (x ^ n / n.factorial) x := by
      refine ((hasDerivAt_pow (n + 1) x).div_const _).congr_deriv ?_
      have h1 : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
      have h2 : (n + 1 : ℝ) ≠ 0 := by positivity
      rw [Nat.factorial_succ, Nat.add_sub_cancel]
      push_cast
      field_simp
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := y)
      (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => (hd x).hasDerivWithinAt)
      ?_ hB (fun x hx => ?_) (Set.right_mem_Icc.mpr hy)
    · simp [remainder, sum_range_succ']
    · rw [norm_mul, norm_I, mul_one]
      exact ih hx.1

/-- The sharp bound on the imaginary axis. -/
theorem remainder_le (n : ℕ) (y : ℝ) : ‖remainder n (y * I)‖ ≤ |y| ^ n / n.factorial := by
  rcases le_total 0 y with h | h
  · rw [abs_of_nonneg h]
    exact remainder_nonneg_le n h
  · rw [abs_of_nonpos h]
    have h1 := remainder_nonneg_le n (neg_nonneg.mpr h)
    have h2 : remainder n ((-y : ℝ) * I) = (starRingEnd ℂ) (remainder n (y * I)) := by
      simp only [remainder, map_sub, map_sum, map_div₀, map_pow, map_mul, conj_ofReal, conj_I,
        ← exp_conj, map_natCast]
      push_cast
      ring_nf
    rwa [h2, norm_conj] at h1

theorem remainder_tendsto (z : ℂ) : Filter.Tendsto (fun n => remainder n z) Filter.atTop (nhds 0) := by
  have h : HasSum (fun n : ℕ => z ^ n / n.factorial) (exp z) := by
    rw [exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp z
  have h1 := h.tendsto_sum_nat.const_sub (exp z)
  rwa [sub_self] at h1

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Weight
end
