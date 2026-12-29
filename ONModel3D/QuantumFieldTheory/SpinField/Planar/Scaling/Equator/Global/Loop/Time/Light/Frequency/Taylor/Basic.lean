module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic

/-! # Taylor polynomials centered at one -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Frequency

open Polynomial

def series (f : ℂ → ℂ) (N : ℕ) : Polynomial ℂ :=
  ∑ k ∈ Finset.range (N + 1), C (((k.factorial : ℂ)⁻¹) * iteratedDeriv k f 1) * (X - 1)^k

theorem series_degree (f : ℂ → ℂ) (N : ℕ) : (series f N).natDegree ≤ N := by
  unfold series
  refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
  have hX : (X - 1 : Polynomial ℂ).natDegree ≤ 1 := by
    simpa only [C_1] using natDegree_X_sub_C_le (1 : ℂ)
  calc
    _ ≤ (C (((k.factorial : ℂ)⁻¹) * iteratedDeriv k f 1)).natDegree +
      (((X - 1 : Polynomial ℂ)^k).natDegree) := natDegree_mul_le
    _ = ((X - 1 : Polynomial ℂ)^k).natDegree := by rw [natDegree_C, zero_add]
    _ ≤ k := by simpa only [mul_one] using natDegree_pow_le_of_le k hX
    _ ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)

theorem series_eval (f : ℂ → ℂ) (N : ℕ) (z : ℂ) :
    (series f N).eval z =
      ∑ k ∈ Finset.range (N + 1), ((k.factorial : ℂ)⁻¹ * iteratedDeriv k f 1) * (z - 1)^k := by
  simp only [series, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Frequency
end
