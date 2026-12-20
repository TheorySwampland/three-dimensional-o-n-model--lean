module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer.Feature
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The squared coefficients in the raising part of the feature operator
in embedding/polynomial.md, lines 26–51. Their successive ratio is
β / (n + 1) times (1 + d / (n + 1)). -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField

open Filter QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail
open scoped Topology

variable {β : ℝ}

private theorem sq_succ (hβ : 0 < β) (n : ℕ) :
    Layer.coefficient β (n+1) ^ 2 = Layer.coefficient β n ^ 2 * β / (n+1 : ℝ) := by
  rw [Layer.coefficient_sq hβ, Layer.coefficient_sq hβ, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ, mul_inv_rev]
  ring

theorem summable_up (hβ : 0 < β) (d : ℕ) :
    Summable (fun n : ℕ => (Layer.coefficient β n ^ 2 / Layer.coefficient β (n+d))^2) := by
  refine summable_of_ratio_test_tendsto_lt_one zero_lt_one
    (Eventually.of_forall fun n => ?_) ?_
  · exact (sq_pos_of_pos (div_pos (sq_pos_of_pos (Layer.coefficient_pos hβ n))
      (Layer.coefficient_pos hβ (n+d)))).ne'
  · have ht := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h := (ht.const_mul β).mul ((ht.const_mul (d : ℝ)).const_add 1)
    rw [mul_zero,zero_mul] at h
    refine h.congr (fun n => ?_)
    have h₁ := Layer.coefficient_pos hβ n
    have h₂ := Layer.coefficient_pos hβ (n+d)
    simp only [Real.norm_of_nonneg (sq_nonneg _)]
    simp only [div_pow, Nat.add_right_comm n 1 d, sq_succ hβ, Nat.cast_add]
    field_simp
    ring

theorem up_sum_le (hβ : 0 < β) (d M : ℕ) :
    (∑ n ∈ Finset.range M, (Layer.coefficient β n ^ 2 / Layer.coefficient β (n+d))^2) ≤
      ∑' n : ℕ, (Layer.coefficient β n ^ 2 / Layer.coefficient β (n+d))^2 :=
  (summable_up hβ d).sum_le_tsum _ fun _ _ => sq_nonneg _

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField
end
