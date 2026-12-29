module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Distance
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Distance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Mixture moments on the boxes below the spatial cutoff and the
unit bound above it give the first improvement of the strong distance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain

open Finset Reference
open Meet (Pair contrast)
open Meet.Reading (record)
open scoped Classical

/-- The mass where the absolute contrast exceeds the threshold,
measured in the arithmetic mixture of the two laws. -/
def badMass (P : Pair) (t : ℝ) : ℝ :=
  ∑ x ∈ P.atoms.filter (fun x => t < |contrast (P.p x) (P.q x)|), (P.p x + P.q x) / 2

private theorem moment_le_bad (P : Pair) (htotal : ∑ x ∈ P.atoms, (P.p x + P.q x) / 2 = 1)
    {t : ℝ} (ht : 0 ≤ t) (k : ℕ) : P.moment k ≤ t ^ k + badMass P t := by
  calc
    _ ≤ ∑ x ∈ P.atoms, ((P.p x + P.q x) / 2 * t ^ k +
        if t < |contrast (P.p x) (P.q x)| then (P.p x + P.q x) / 2 else 0) := by
      apply sum_le_sum
      intro x hx
      have hm := div_nonneg (add_nonneg (P.left x hx) (P.right x hx)) zero_le_two
      by_cases h : t < |contrast (P.p x) (P.q x)|
      · rw [ite_eq_left h]
        exact (mul_le_of_le_one_right hm (pow_le_one₀ (abs_nonneg _)
          (abs_contrast_le_one (P.left x hx) (P.right x hx)))).trans
          (le_add_of_nonneg_left (mul_nonneg hm (pow_nonneg ht _)))
      · rw [ite_eq_right h, add_zero]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (le_of_not_gt h) _) hm
    _ = _ := by rw [sum_add_distrib, ← sum_mul, htotal, one_mul, badMass, sum_filter]

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

theorem record_moment_le_bad {d : ℝ} {k : ℕ} (hd : 0 < d) (hd' : d ≤ 1/2) (hk : 2 ≤ k)
    (p q : Letters A) (B : Finset Site)
    (hb : badMass (record p q B) (d ^ 2) ≤ d ^ (2 * k)) :
    (record p q B).moment k ≤ d ^ k := by
  have ht : ∑ x ∈ (record p q B).atoms,
      ((record p q B).p x + (record p q B).q x) / 2 = 1 := by
    simp only [record, ← sum_div, sum_add_distrib, Meet.Reading.total]
    norm_num
  have hhalf : 2 * d ^ k ≤ 1 := by
    have h := pow_le_pow_of_le_one hd.le (hd'.trans (by norm_num : (1/2 : ℝ) ≤ 1))
      (show 1 ≤ k by omega)
    rw [pow_one] at h
    linarith only [h, hd']
  calc
    _ ≤ (d ^ 2) ^ k + badMass (record p q B) (d ^ 2) :=
      moment_le_bad _ ht (sq_nonneg d) k
    _ ≤ (d ^ 2) ^ k + d ^ (2 * k) := add_le_add le_rfl hb
    _ = (2 * d ^ k) * d ^ k := by
      rw [← pow_mul, two_mul k, pow_add]
      ring
    _ ≤ d ^ k := mul_le_of_le_one_left (pow_nonneg hd.le _) hhalf

theorem initial_of_moments {d : ℝ} {k : ℕ} (hd : 0 < d) (hk : 2 ≤ k)
    (p q : Letters A)
    (hb : ∀ n : ℕ, (1 + (n : ℝ)) ^ 4 * d < 1 → (record p q (box n)).moment k ≤ d ^ k) :
    distance k 4 p q ≤ d := by
  apply ciSup_le
  intro n
  have hW : 0 < (1 + (n : ℝ)) ^ 4 := by positivity
  by_cases h : (1 + (n : ℝ)) ^ 4 * d < 1
  · have hk₀ : k ≠ 0 := by omega
    have hh := Real.rpow_le_rpow (record_bounds k p q (box n)).1 (hb n h)
      (inv_nonneg.mpr (Nat.cast_nonneg k))
    rw [Real.pow_rpow_inv_natCast hd.le hk₀] at hh
    apply (div_le_iff₀ hW).mpr
    exact hh.trans (le_mul_of_one_le_right hd.le (one_le_pow₀
      (le_add_of_nonneg_right (Nat.cast_nonneg n))))
  · refine (term_le_tail k 4 p q n).trans ?_
    rw [← one_div, div_le_iff₀ hW, mul_comm d]
    exact le_of_not_gt h

theorem initial {d : ℝ} {k : ℕ} (hd : 0 < d) (hd' : d ≤ 1/2) (hk : 2 ≤ k)
    (p q : Letters A)
    (hb : ∀ n : ℕ, (1 + (n : ℝ)) ^ 4 * d < 1 →
      badMass (record p q (box n)) (d ^ 2) ≤ d ^ (2 * k)) :
    distance k 4 p q ≤ d :=
  initial_of_moments hd hk p q fun n hn => record_moment_le_bad hd hd' hk p q _ (hb n hn)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain
end
