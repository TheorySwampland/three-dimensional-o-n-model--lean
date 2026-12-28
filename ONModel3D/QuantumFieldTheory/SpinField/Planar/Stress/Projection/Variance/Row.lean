module

public import MaximalCorrelation.OddBound
public import MaximalCorrelation.LineGradient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A line of different observables

We allow the reading to change with the layer index. For a family of
odd readings, the reflection estimate controls the mixed covariance by
one lag from each of the two individual reflection profiles.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Spatial

open MeasureTheory ProbabilityTheory Finset
open QFTInfra.LatticeMaximalCorrelation

variable {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)} [IsFiniteMeasure μ]
    {F G : Configuration S → ℝ} {N p : ℕ} {n : Normal}

private theorem row_sum {b : ℕ → ℝ} (hb : ∀ k, 0 ≤ b k)
    {i : ℕ} (hi : i ∈ range N) :
    ∑ j ∈ range N, b (Nat.dist i j) ≤ 2 * ∑ k ∈ range N, b k :=
  sum_lag_row_le (q := fun i j => b (Nat.dist i j)) hb
    (fun i j => congrArg b (Nat.dist_comm _ _))
    (fun i j hij => by simp [Nat.dist, Nat.sub_eq_zero_of_le hij]) hi

theorem line_quadratic (hμ : IsReflectionPositiveState μ) (a : Site)
    (U : ℕ → Configuration S → ℝ) (hU : ∀ i, MemLp (U i) 2 μ)
    (b : ℕ → ℕ → ℝ) (hb : ∀ i k, 0 ≤ b i k)
    (h : ∀ i j k : ℕ, k = j - i → i ≤ j →
      2 * covariance (U i) (shift (k • a) (U j)) μ ≤ b i k + b j k)
    (N : ℕ) :
    variance (∑ i ∈ range N, shift (i • a) (U i)) μ ≤
      2 * ∑ i ∈ range N, ∑ k ∈ range N, b i k := by
  let V (i : ℕ) := shift (i • a) (U i)
  let K (i j : ℕ) := b i (Nat.dist i j)
  have h₁ (i j : ℕ) (hij : i ≤ j) :
      2 * covariance (V i) (V j) μ ≤ K i j + K j i := by
    rw [show K i j = b i (j - i) by simp [K, Nat.dist, Nat.sub_eq_zero_of_le hij],
      show K j i = b j (j - i) by simp [K, Nat.dist, Nat.sub_eq_zero_of_le hij],
      cov_nsmul_sub hμ a (hU i) (hU j) hij]
    exact h i j _ rfl hij
  have h₂ (i j : ℕ) : 2 * covariance (V i) (V j) μ ≤ K i j + K j i := by
    rcases le_total i j with hij | hij
    · exact h₁ _ _ hij
    · rw [covariance_comm, add_comm]
      exact h₁ _ _ hij
  have h₃ := sum_le_sum (s := range N) (fun i _ =>
    sum_le_sum (s := range N) (fun j _ => h₂ i j))
  simp only [← mul_sum, sum_add_distrib] at h₃
  rw [sum_comm (f := fun i j => K j i)] at h₃
  have hs : (∑ i ∈ range N, ∑ j ∈ range N, K i j) ≤
      2 * ∑ i ∈ range N, ∑ j ∈ range N, b i j := by
    rw [mul_sum]
    exact sum_le_sum (fun i hi => row_sum (hb i) hi)
  change variance (∑ i ∈ range N, V i) μ ≤ _
  rw [variance_sum' (fun i _ => mem_shift hμ _ (hU i))]
  linarith only [h₃, hs]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Spatial
end
