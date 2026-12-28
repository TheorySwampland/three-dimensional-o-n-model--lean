module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram.Interpolate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Removing the endpoints of a determinant estimate

The two prefactors may depend on the entire family of test words.
Only their independence of the number of annuli is used. The factorial
gain gives the explicit counting estimate at a fixed energy cutoff.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Volume

open Filter
open scoped Topology

theorem compare_bases {a b A B : ℝ} (ha : 0 < a) (hA : 0 < A) (hB : 0 < B)
    (h : ∀ m : ℕ, A * a^m ≤ B * b^m) : a ≤ b := by
  have hb : 0 < b := by
    have h₁ := h 1
    rw [pow_one,pow_one] at h₁
    exact pos_of_mul_pos_right ((mul_pos hA ha).trans_le h₁) hB.le
  by_contra! hn
  have ht : Tendsto (fun m : ℕ => B * (b/a)^m) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (div_pos hb ha).le
        ((div_lt_one ha).mpr hn)).const_mul B
  obtain ⟨m,hm⟩ := (ht.eventually_lt_const hA).exists
  rw [div_pow,← mul_div_assoc,div_lt_iff₀ (pow_pos ha _)] at hm
  exact hm.not_ge (h m)

/-- Squaring clears the square root of the factorial. The loss is
one factor of the base of the natural logarithm. -/
theorem count_bound {a C : ℝ} (ha : 0 < a) (hC : 0 < C) {k : ℕ}
    (h : a^k ≤ C^k / Real.sqrt (k.factorial : ℝ)) :
    (k : ℝ) ≤ Real.exp 1 * C^2 / a^2 := by
  by_cases hk : k = 0
  · rw [hk,Nat.cast_zero]
    positivity
  have hf : 0 < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h₁ := (le_div_iff₀ (Real.sqrt_pos.mpr hf)).mp h
  have h₂ := pow_le_pow_left₀ (by positivity) h₁ 2
  rw [mul_pow,Real.sq_sqrt hf.le,← pow_mul,← pow_mul,
    Nat.mul_comm k 2,pow_mul,pow_mul] at h₂
  have h₃ := StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram.factorial_cost k
  rw [le_div_iff₀ (sq_pos_of_pos ha)]
  apply le_of_pow_le_pow_left₀ hk (by positivity)
  rw [mul_pow,mul_pow]
  calc
    _ = ((k : ℝ)^k / k.factorial) * ((a^2)^k * (k.factorial : ℝ)) := by field_simp
    _ ≤ _ := mul_le_mul h₃ h₂ (by positivity) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Volume
end
