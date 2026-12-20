module

public import ONModel3D.StatisticalMechanics.Lateral.Step
public import ONModel3D.StatisticalMechanics.Lateral.Buffer
import ONModel3D.StatisticalMechanics.Lateral.Rayleigh

/-! Iteration of the single-step bounds for a finite string of insertions,
ising-ii/lateral.md, lines 16–28, and os/vector/surface.md, lines 78–88. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Lateral

open MeasureTheory Prism

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [CompactSpace X]
    [OpensMeasurableSpace X] [SecondCountableTopology X] [T2Space X]
    (A : Transfer X)

omit [CompactSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X] [T2Space X] in
private theorem pairing_self_nonneg (F : C(X, ℝ)) : 0 ≤ A.pairing F F :=
  integral_nonneg fun _ => mul_self_nonneg _

theorem sqrt_push_le {D : C(X × X, ℝ)} {c : ℝ} (h : BoundedStep A D c) (G : C(X, ℝ)) :
    Real.sqrt (A.pairing (push A D G) (push A D G)) ≤
      Real.exp (speed A) * Real.exp c * Real.sqrt (A.pairing G G) := by
  let F := push A D G
  rcases (pairing_self_nonneg A F).eq_or_lt with h0 | hp
  · change Real.sqrt (A.pairing F F) ≤ _
    rw [← h0, Real.sqrt_zero]
    exact mul_nonneg (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le (Real.sqrt_nonneg _)
  · apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr hp)
    change Real.sqrt (A.pairing F F) * Real.sqrt (A.pairing F F) ≤ _
    rw [Real.mul_self_sqrt hp.le]
    exact (le_abs_self _).trans ((h F G).trans_eq (by ac_rfl))

variable (U : ℤ → C(X × X, ℝ)) (c : ℤ → ℝ) (s : ℤ) (n : ℕ)
    (h : ∀ l ∈ Finset.range n, BoundedStep A (U (s + l)) (c (s + l)))

include h

theorem sqrt_run_le (G : C(X, ℝ)) :
    Real.sqrt (A.pairing (run A U s n G) (run A U s n G)) ≤
      Real.exp (speed A)^n * Real.exp (∑ l ∈ Finset.range n, c (s + l)) *
      Real.sqrt (A.pairing G G) := by
  induction n generalizing s with
  | zero => simp only [run_zero, pow_zero, Finset.range_zero, Finset.sum_empty, Real.exp_zero,
      one_mul, le_refl]
  | succ n ih =>
    have h₀ : BoundedStep A (U s) (c s) := by
      simpa only [Nat.cast_zero, add_zero] using h 0 (Finset.mem_range.mpr (Nat.succ_pos n))
    have hh (l : ℕ) : s + (↑(l + 1 : ℕ) : ℤ) = s + 1 + l := by omega
    have h₁ : ∀ l ∈ Finset.range n, BoundedStep A (U (s + 1 + l)) (c (s + 1 + l)) := by
      intro l hl
      rw [← hh]
      exact h _ (Finset.mem_range.mpr (Nat.succ_lt_succ (Finset.mem_range.mp hl)))
    rw [run_succ]
    refine (sqrt_push_le A h₀ _).trans ((mul_le_mul_of_nonneg_left (ih (s + 1) h₁)
      (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le).trans_eq ?_)
    rw [pow_succ, Finset.sum_range_succ', Real.exp_add]
    simp only [hh, Nat.cast_zero, add_zero]
    ac_rfl

theorem pairing_run_le (F G : C(X, ℝ)) :
    |A.pairing F (run A U s n G)| ≤
      Real.exp (speed A)^n * Real.exp (∑ l ∈ Finset.range n, c (s + l)) *
      Real.sqrt (A.pairing F F) * Real.sqrt (A.pairing G G) := by
  have hcs := Real.sqrt_le_sqrt (pairing_sq_le A F (run A U s n G))
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (pairing_self_nonneg A F)] at hcs
  refine hcs.trans ((mul_le_mul_of_nonneg_left (sqrt_run_le A U c s n h G)
    (Real.sqrt_nonneg _)).trans_eq ?_)
  ac_rfl

theorem state_run_le (i j : ℕ) :
    A.pairing (A.state i) (run A U s n (A.state j)) / A.partition (i + n + j) ≤
      buffer A i j n * Real.exp (∑ l ∈ Finset.range n, c (s + l)) := by
  have hp := pairing_run_le A U c s n h (A.state i) (A.state j)
  rw [A.state_pairing, A.state_pairing, ← two_mul, ← two_mul] at hp
  refine (div_le_div_of_nonneg_right ((le_abs_self _).trans hp) (A.partition_pos _).le).trans_eq ?_
  rw [buffer, div_mul_eq_mul_div]
  ac_rfl

end QFTModel.ONModel3D.StatisticalMechanics.Lateral
end
