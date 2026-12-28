module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Region.Definition
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! A single endpoint in the outer cone dominates the entire inner
box coordinatewise after a fixed number of dyadic steps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Transfer

open Filter NonGaussian

open Threshold.Region (InOuter)

theorem tip {δ : ℝ} (hδ : 0 < δ) (L : ℕ) :
    ∃ M : ℕ, ∀ i j : ℕ, i+M ≤ j → ∃ v : Site, InOuter δ (2^j) v ∧
      (2 : ℝ)^j ≤ ‖v‖ ∧ ∀ w ∈ box (L * 2^i), w ≤ v := by
  have ht := tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1:ℝ) < 2)
  obtain ⟨M, h₁, h₂⟩ := ((ht.eventually_ge_atTop (L:ℝ)).and
    (ht.eventually_ge_atTop ((L:ℝ) / δ))).exists
  refine ⟨M, ?_⟩
  intro i j hij
  let r : ℕ := L * 2^i
  let R : ℕ := 2^j
  have he : (2:ℝ)^M * 2^i ≤ (R:ℝ) := by
    rw [← pow_add, Nat.add_comm]
    simpa only [R, Nat.cast_pow, Nat.cast_two] using pow_le_pow_right₀ (one_le_two : (1:ℝ) ≤ 2) hij
  have hr : r ≤ R := by
    exact_mod_cast (mul_le_mul_of_nonneg_right h₁ (show 0 ≤ (2:ℝ)^i by positivity)).trans he
  have hs : (r:ℝ) ≤ δ * (R:ℝ) := by
    rw [show r = L*2^i from rfl, Nat.cast_mul, Nat.cast_pow, Nat.cast_two]
    exact (mul_le_mul_of_nonneg_right ((div_le_iff₀' hδ).mp h₂) (by positivity)).trans
      ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left he hδ.le))
  let v : Site := fun k => if k = 0 then R else r
  have hv : InOuter δ R v := by
    have ht₀ : (v 0 : ℝ) = R := by simp [v]
    refine ⟨ht₀.ge, ht₀.le.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num)), ?_⟩
    refine (pi_norm_le_iff_of_nonneg ((Nat.cast_nonneg _).trans hs)).mpr ?_
    intro k
    by_cases hk : k = 0
    · simpa [hk] using (Nat.cast_nonneg _).trans hs
    · simpa [v, hk, Int.norm_eq_abs] using hs
  refine ⟨v, hv, ?_, ?_⟩
  · simpa only [R, Nat.cast_pow, Nat.cast_two] using hv.norm_lower
  · intro w hw k
    have hw' : w k ≤ (r:ℤ) := (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hw k)).2
    refine hw'.trans ?_
    unfold v
    split
    · exact_mod_cast hr
    · exact le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Transfer
end
