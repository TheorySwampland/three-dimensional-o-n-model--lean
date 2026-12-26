module

public import ONModel3D.StatisticalMechanics.Cylinder.Cyclic.Holder
public import ONModel3D.StatisticalMechanics.Cylinder.Cyclic.Functional
public import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic

/-! Real cyclic trace bounds for a positive buffer before or after each insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Cyclic

open PhaseDiagram.Decay.Deficit Matrix Finset
open scoped Matrix.Norms.L2Operator InnerProductSpace

variable {I : Type} [Fintype I] [DecidableEq I] {D Q U : Matrix I I ℝ} {P k m : ℕ}

theorem abs_dot_le (A : Matrix I I ℝ) (x : I → ℝ) (hx : x ⬝ᵥ x = 1) :
    |(A *ᵥ x) ⬝ᵥ x| ≤ ‖A‖ := by
  rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs]
  have h : ((A *ᵥ x) ⬝ᵥ x) ^ 2 ≤ ((A *ᵥ x) ⬝ᵥ (A *ᵥ x)) * (x ⬝ᵥ x) := by
    simpa only [sq, dotProduct] using sum_mul_sq_le_sq_mul_sq univ (A *ᵥ x) x
  rw [hx, mul_one] at h
  simpa only [hx, mul_one] using h.trans (dot_le A x)

theorem abs_trace_one (hD : D.PosSemidef) (A : Matrix I I ℝ) :
    |(A * D).trace| ≤ D.trace * ‖A‖ := by
  have hsum := trace_pow hD.isHermitian 1
  simp only [pow_one] at hsum
  conv_lhs => rw [Schatten.spectral hD.isHermitian, Matrix.mul_sum, trace_sum]
  rw [hsum, Finset.sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [Matrix.mul_smul, trace_smul, smul_eq_mul, abs_mul, abs_of_nonneg (hD.eigenvalues_nonneg i),
    mul_vecMulVec, trace_vecMulVec]
  exact mul_le_mul_of_nonneg_left (abs_dot_le _ _ (by
    rw [Schatten.eigenvector_dot, ite_eq_left rfl])) (hD.eigenvalues_nonneg i)

theorem trace_word (hm : 2 ≤ m) (hD : D.PosSemidef) (P : ℕ) (A B : Fin m → Matrix I I ℝ)
    (h : ∀ i, Schatten.norm m (B i) ≤ Schatten.norm m (D ^ P) * ‖A i‖) :
    |(List.ofFn B).prod.trace| ≤ (D ^ (P*m)).trace * ∏ i, ‖A i‖ := by
  refine (holder hm B).trans ?_
  refine (prod_le_prod₀ (fun _ _ => Schatten.norm_nonneg _ _) (fun i _ => h i)).trans_eq ?_
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, norm_pow_trace (hD.pow P)
    (by omega), ← pow_mul]

theorem trace_left (hm : 0 < m) (hD : D.PosSemidef) (P : ℕ) (A : Fin m → Matrix I I ℝ) :
    |(List.ofFn fun i => D ^ P * A i).prod.trace| ≤ (D ^ (P*m)).trace * ∏ i, ‖A i‖ := by
  by_cases h : m = 1
  · subst m
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
      Fin.prod_univ_one]
    rw [trace_mul_comm]
    exact abs_trace_one (hD.pow P) _
  have h' : 1 < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
  refine trace_word (by omega) hD P A _ (fun i => ?_)
  rw [← top_eq (A i)]
  exact Schatten.norm_mul_top_le h' _ _

theorem trace_right (hm : 0 < m) (hD : D.PosSemidef) (P : ℕ) (A : Fin m → Matrix I I ℝ) :
    |(List.ofFn fun i => A i * D ^ P).prod.trace| ≤ (D ^ (P*m)).trace * ∏ i, ‖A i‖ := by
  by_cases h : m = 1
  · subst m
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
      Fin.prod_univ_one]
    exact abs_trace_one (hD.pow P) _
  have h' : 1 < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
  refine trace_word (by omega) hD P A _ (fun i => ?_)
  rw [← top_eq (A i), mul_comm]
  exact Schatten.norm_mul_le_top h' _ _

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Cyclic
end
