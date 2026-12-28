module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Ratio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Relative estimates for a pair of true laws from the two local-kernel
approximations, on their common good support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Sparse

open Real Filter Finset

variable {p q P Q δ η : ℝ}

theorem ratio_close (hp : 0 < P) (hq : 0 < Q) (he : |log (P/Q)| ≤ η) (hη : η ≤ 1) :
    |P/Q - 1| ≤ 2 * η := by
  have hu := Real.abs_exp_sub_one_le (he.trans hη)
  rw [Real.exp_log (div_pos hp hq)] at hu
  exact hu.trans (mul_le_mul_of_nonneg_left he (by norm_num))

private theorem log_small (hp : 0 ≤ p) (hP : 0 < P) (hδ : 0 ≤ δ) (hd : δ ≤ 1/4)
    (he : |p-P| ≤ δ * P) : 0 < p ∧ |log (p/P)| ≤ 4*δ := by
  have hs := add_pos_of_nonneg_of_pos hp hP
  have hc : |contrast p P| ≤ 4*δ / 4 := by
    rw [contrast, abs_div, abs_of_pos hs, div_le_iff₀ hs]
    exact he.trans (by linarith only [mul_nonneg hp hδ])
  obtain ⟨h, _, hl⟩ := log_of_contrast hs (by positivity) (by linarith only [hd]) hc
  exact ⟨h, hl⟩

theorem compare_mass (hP : 0 < P) (hQ : 0 < Q)
    (hu : |log (P/Q)| ≤ η) (hη : η ≤ 1/4) : P ≤ 2*Q ∧ Q ≤ 2*P := by
  have ht := ratio_close hP hQ hu (show η ≤ 1 by linarith only [hη])
  constructor
  · apply (div_le_iff₀ hQ).mp
    linarith only [hη, (le_abs_self _).trans ht]
  · have hl : 1/2 ≤ P/Q := by linarith only [hη, (neg_le_abs _).trans ht]
    linarith only [(le_div_iff₀ hQ).mp hl]

/-- Transfer the approximate log ratio back to the true path. The two
approximation errors are tested only relative to Q on this good atom. -/
theorem relative (hp : 0 ≤ p) (hq : 0 ≤ q) (hP : 0 < P) (hQ : 0 < Q)
    (hu : |log (P/Q)| ≤ η) (hη : η ≤ 1/4)
    (hδ : 0 ≤ δ) (hd : δ ≤ 1/16) (he : |p-P| + |q-Q| ≤ δ * Q) :
    0 < p ∧ 0 < q ∧ |log (p/q) - log (P/Q)| ≤ 12 * δ ∧ |p/q-1| ≤ 2*(η+12*δ) := by
  have hb := (compare_mass hP hQ hu hη).2
  have he₁ := (le_add_of_nonneg_right (abs_nonneg (q-Q))).trans he
  have he₂ := (le_add_of_nonneg_left (abs_nonneg (p-P))).trans he
  obtain ⟨hp', hl⟩ := log_small hp hP (by positivity : 0 ≤ 2*δ)
    (by linarith only [hd]) (he₁.trans (by
      rw [mul_right_comm]
      nlinarith only [hδ, hb]))
  obtain ⟨hq', hr⟩ := log_small hq hQ hδ (by linarith only [hd]) he₂
  have hs : |log (p/q) - log (P/Q)| ≤ 12 * δ := by
    have hdiff : log (p/q) - log (P/Q) = log (p/P) - log (q/Q) := by
      rw [Real.log_div hp'.ne' hq'.ne', Real.log_div hP.ne' hQ.ne',
        Real.log_div hp'.ne' hP.ne', Real.log_div hq'.ne' hQ.ne']
      ring
    rw [hdiff]
    exact (abs_sub _ _).trans (by linarith only [hl, hr])
  have ht : |log (p/q)| ≤ η + 12*δ := by
    rw [← sub_add_cancel (log (p/q)) (log (P/Q))]
    exact (abs_add_le _ _).trans (by linarith only [hs, hu])
  exact ⟨hp', hq', hs, ratio_close hp' hq' ht (by linarith only [hη, hd])⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Sparse
