module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Budget.Mass.Ratio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Translate the first-crossing estimate of growth/height.md (4) into
the upper bound of growth/README.md (2). Each endpoint constant is paid
once, independently of the number of segments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Budget

variable {X M : ℕ → ℝ} {η c τ A B U D δ : ℝ} {I V k₀ k J N : ℕ} {L : List Segment}

/-- Positivity of the last mass suffices for all earlier divisions. -/
theorem mass_positive_of_last {m : ℕ} (hdec : ∀ i < m, M (i + 1) ≤ M i)
    (h : 0 < M m) : ∀ i ≤ m, 0 < M i := by
  intro i hi
  induction hi using Nat.decreasingInduction with
  | self => exact h
  | of_succ j hj ih => exact ih.trans_le (hdec j hj)

/-- The undivided estimates also cover histories of zero response before
averaging. Only the final total mass needs to be strictly positive. -/
theorem MassBounds.of_retained (hX : ∀ n, 0 < X n)
    (hL : Admissible (dyadicLog X) η k₀ k J N L)
    (hdec : ∀ i < L.length, M (i + 1) ≤ M i) (hlast : 0 < M L.length)
    (hshort : ∀ (i : ℕ) (hi : i < L.length), I ≤ i → V ≤ L[i].v → L[i].long = false →
      M (i + 1) ≤ (2 : ℝ) ^ (-c) * M i)
    (hlong : ∀ (i : ℕ) (hi : i < L.length), I ≤ i → V ≤ L[i].v → L[i].long = true →
      M (i + 1) ≤ (2 : ℝ) ^ (τ * k) * Real.sqrt (X (2 ^ L[i].u) / X (2 ^ L[i].v)) * M i) :
    MassBounds (dyadicLog X) c τ I V L M := by
  have hp := mass_positive_of_last hdec hlast
  exact MassBounds.of_ratio hX hL hp hdec
    (fun i hi hI hV h => (div_le_iff₀ (hp i hi.le)).mpr (hshort i hi hI hV h))
    (fun i hi hI hV h => (div_le_iff₀ (hp i hi.le)).mpr (hlong i hi hI hV h))

/-- First crossing bounds the total logarithmic loss in terms of a
common height increment bound U. -/
theorem neg_log_ratio_le_of_crossing {P Q : ℝ}
    (hX : ∀ n, 0 < X n) (hP : 0 < P) (hA : 0 < A) (hB : 0 < B) (hU : 0 < U)
    (hin : P ≤ A * X (2 ^ N)) (hout : (2 : ℝ) ^ N / U ≤ B * Q) :
    -Real.logb 2 (Q / P) ≤ dyadicLog X N - N + Real.logb 2 U +
      (Real.logb 2 A + Real.logb 2 B) := by
  have hr : 0 < (2 : ℝ) ^ N / U := by positivity
  have hQ := pos_of_mul_pos_right (hr.trans_le hout) hB.le
  have hi := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hP hin
  have ho := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hr hout
  rw [Real.logb_mul hA.ne' (hX _).ne'] at hi
  rw [Real.logb_div (by positivity) hU.ne', logb_two_pow, Real.logb_mul hB.ne' hQ.ne'] at ho
  rw [Real.logb_div hQ.ne' hP.ne', dyadicLog]
  linarith only [hi, ho]

/-- Height bound (1) and first crossing (4) on the same selected list.
The factor converting from natural to binary logarithms is explicit. -/
theorem MassBounds.upper_of_crossing (hM : MassBounds (dyadicLog X) c τ I V L M)
    (hX : ∀ n, 0 < X n) (hA : 0 < A) (hB : 0 < B) (hU : 0 < U)
    (hin : M 0 ≤ A * X (2 ^ N)) (hout : (2 : ℝ) ^ N / U ≤ B * M L.length)
    (hwave : U ≤ Real.exp (D * δ * longCount L + D / (k₀ : ℝ) ^ 2 * shortCount L)) :
    -Real.logb 2 (M L.length / M 0) ≤ dyadicLog X N - N +
      D / Real.log 2 * δ * longCount L + D / Real.log 2 / (k₀ : ℝ) ^ 2 * shortCount L +
      (Real.logb 2 A + Real.logb 2 B) := by
  have hb := neg_log_ratio_le_of_crossing hX (hM.positive 0 (Nat.zero_le _)) hA hB hU hin hout
  have hw := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hU hwave
  have he (a : ℝ) : Real.logb 2 (Real.exp a) = a / Real.log 2 := by
    rw [Real.logb, Real.log_exp]
  rw [he] at hw
  refine hb.trans ((add_le_add_left (add_le_add_right hw _) _).trans_eq ?_)
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Budget
end
