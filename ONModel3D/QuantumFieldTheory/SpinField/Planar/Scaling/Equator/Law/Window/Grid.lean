module

public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

/-! A uniform estimate on one late block controls every longer grid
from any allowed starting time. The loss is independent of the length
and consists of a possible initial segment and one final block. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Window

open Filter Set
open scoped Classical

def count (A : Set ℝ) (r t : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, A.indicator (fun _ => (1 : ℝ)) (t + i * r)

theorem count_card (A : Set ℝ) (r t : ℝ) (n : ℕ) :
    count A r t n = ((Finset.range n).filter (fun i : ℕ => t + i * r ∈ A)).card := by
  simp [count, Set.indicator, ← Finset.sum_filter]

theorem count_add (A : Set ℝ) (r t : ℝ) (n m : ℕ) :
    count A r t (n + m) = count A r t n + count A r (t + n * r) m := by
  simp only [count, Finset.sum_range_add, Nat.cast_add, add_mul, add_assoc]

theorem count_le (A : Set ℝ) (r t : ℝ) (n : ℕ) : count A r t n ≤ n := by
  rw [count_card, Nat.cast_le]
  exact (Finset.card_filter_le ..).trans (Finset.card_range n).le

variable {A : Set ℝ} {r b ε : ℝ} {n : ℕ}

private theorem late_bound (hr : 0 < r) (he : 0 < ε) (hn : 0 < n)
    (h : ∀ t ≥ b, count A r t n ≤ ε * n) (m : ℕ) (t : ℝ) (ht : b ≤ t) :
    count A r t m ≤ ε * m + n := by
  induction m using Nat.strong_induction_on generalizing t with
  | ind m ih =>
    rcases lt_or_ge m n with hm | hm
    · exact (count_le A r t m).trans ((Nat.cast_le.mpr hm.le).trans
        (le_add_of_nonneg_left (by positivity)))
    have hrec := ih (m - n) (by omega) (t + n * r)
      (ht.trans (le_add_of_nonneg_right (by positivity)))
    have hstep := h t ht
    have hadd := count_add A r t n (m - n)
    rw [Nat.add_sub_of_le hm] at hadd
    rw [hadd]
    rw [Nat.cast_sub hm] at hrec
    linarith only [hrec, hstep]

theorem grid_bound (hr : 0 < r) (he : 0 < ε) (hn : 0 < n)
    (h : ∀ᶠ t in atTop, count A r t n ≤ ε * n) (t₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ t₀, ∀ m : ℕ, count A r t m ≤ ε * m + C := by
  obtain ⟨b, hb⟩ := eventually_atTop.mp h
  obtain ⟨k, hk⟩ := exists_nat_gt ((b - t₀) / r)
  have hkr := (div_lt_iff₀ hr).mp hk
  refine ⟨(k : ℝ) + n, by positivity, fun t ht m => ?_⟩
  rcases lt_or_ge m k with hm | hm
  · exact (count_le A r t m).trans ((Nat.cast_le.mpr hm.le).trans
      ((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans (le_add_of_nonneg_left (by positivity))))
  have hrec := late_bound hr he hn hb (m - k) (t + k * r) (by linarith)
  have hadd := count_add A r t k (m - k)
  rw [Nat.add_sub_of_le hm] at hadd
  rw [hadd]
  rw [Nat.cast_sub hm] at hrec
  linarith only [hrec, count_le A r t k, mul_nonneg he.le (Nat.cast_nonneg (α := ℝ) k)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Window
end
