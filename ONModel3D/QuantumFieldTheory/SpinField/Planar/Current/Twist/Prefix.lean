module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Dyadic

/-! Dyadic prefix cost with an arbitrary pattern of successful tests.
An index of zero is allowed as a default when no earlier test succeeded. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist

open MeasureTheory Finset NonGaussian Threshold
open Current.Field (dose magnet)

theorem dyadic_sum_mono {a b : ℕ} (h : a ≤ b) :
    ∑ j ∈ range a, dyadic j ≤ ∑ j ∈ range b, dyadic j :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) fun j _ _ => dyadic_nonneg j

theorem prefix_of_pressure {c C : ℝ} (hc : 0 < c) (hC : 0 < C) (k : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ p : ℕ → ℕ, (∀ j, p j ≤ j) →
      (∀ j, 0 < p j → k ≤ 2 ^ p j →
        ((2 ^ p j : ℕ) : ℝ) ^ 3 * pressure (c / ((2 ^ p j : ℕ) : ℝ)) ≤ C) →
      ∀ N : ℕ, ∑ j ∈ range N, dyadic j ≤ D * (1 + ∑ j ∈ range N, (2 : ℝ) ^ (j-p j)) := by
  obtain ⟨b,hb,D,hD,hstep⟩ := dyadic_step hc hC k
  let U := fun n => ∑ j ∈ range n, dyadic j
  have hu (n : ℕ) : 0 ≤ U n := sum_nonneg fun j _ => dyadic_nonneg j
  refine ⟨2 * (U b + D), mul_pos zero_lt_two (add_pos_of_nonneg_of_pos (hu b) hD), ?_⟩
  intro p hp ht N
  let T := ∑ j ∈ range N, (2 : ℝ) ^ (j-p j)
  have hT : 0 ≤ T := sum_nonneg fun _ _ => by positivity
  have h := sum_le_sum (s := range N) fun j _ => hstep (p j) j (hp j) (ht j)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at h
  have h₁ : U (b+N) - U b ≤ 1/2 * (U (b-3+N) - U (b-3)) + D * T := by
    unfold U
    rw [sum_range_add, sum_range_add _ (b-3), add_sub_cancel_left, add_sub_cancel_left]
    exact h
  have h₂ : U (b-3+N) ≤ U (b+N) := dyadic_sum_mono (by omega)
  have h₃ : U N ≤ U (b+N) := dyadic_sum_mono (by omega)
  change U N ≤ 2 * (U b + D) * (1 + T)
  linarith only [h₁,h₂,h₃,hu (b-3),hD,mul_nonneg (hu b) hT]

/-- One may choose the most recent successful dyadic test for p j.
The bound is uniform over all choices and all prefix lengths. -/
theorem prefix_of_test {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) (hr : RowEstimate ν) (hp : PressureComparison)
    {B : ℝ} (hB : 0 < B) :
    ∃ D : ℝ, 0 < D ∧ ∀ p : ℕ → ℕ, (∀ j, p j ≤ j) →
      (∀ j, 0 < p j → magnet (dose ν (2 ^ p j)) ≤ B * Real.sqrt (boxDensity ν (2 ^ p j))) →
      ∀ N : ℕ, ∑ j ∈ range N, dyadic j ≤ D * (1 + ∑ j ∈ range N, (2 : ℝ) ^ (j-p j)) := by
  obtain ⟨k,_,c,C,hc,hC,h⟩ := pressure_of_test hν hr hp hB
  obtain ⟨D,hD,hd⟩ := prefix_of_pressure hc hC k
  exact ⟨D,hD,fun p h₁ h₂ => hd p h₁ fun j hj hs => h _ hs (h₂ j hj)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist
