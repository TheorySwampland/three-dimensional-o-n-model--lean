module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Setup
import Mathlib.Tactic.Linarith

/-! Peel off complete blocks from the right end of the interval.
The remaining steps lie in the initial exceptional segment or a
single incomplete block. Their cost is uniform in the starting index. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Log

open Filter

theorem of_block {u : ℕ → ℝ} {m : ℕ} (hm : 0 < m) {p : ℝ}
    (hs : ∀ᶠ i : ℕ in atTop, u (i+m) - u i ≤ p*m)
    (hb : ∃ B : ℝ, ∀ i, |u (i+1) - u i| ≤ B) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ i j : ℕ, i ≤ j → u j - u i ≤ D + p*((j : ℝ) - i) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hs
  obtain ⟨B,hB⟩ := hb
  have hstep (i j : ℕ) (hij : i ≤ j) : u j - u i ≤ B * ((j : ℝ) - i) := by
    induction j, hij using Nat.le_induction with
    | base => simp
    | succ j _ ih =>
      rw [Nat.cast_succ]
      linarith only [ih,(abs_le.mp (hB j)).2]
  refine ⟨|B-p| * ((N+m : ℕ) : ℝ), mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _), ?_⟩
  intro i j hij
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases hj : max i N + m ≤ j
    · have hmj : m ≤ j := by omega
      have ht := hN (j-m) (by omega)
      rw [Nat.sub_add_cancel hmj] at ht
      have hu := ih (j-m) (by omega) (by omega)
      rw [Nat.cast_sub hmj] at hu
      linarith only [hu,ht]
    have hl : (j : ℝ) - i ≤ ((N+m : ℕ) : ℝ) := by
      rw [sub_le_iff_le_add]
      exact_mod_cast (show j ≤ N+m+i by omega)
    have he := mul_le_mul (le_abs_self (B-p)) hl (sub_nonneg.mpr (Nat.cast_le.mpr hij))
      (abs_nonneg _)
    linarith only [hstep i j hij,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Log
