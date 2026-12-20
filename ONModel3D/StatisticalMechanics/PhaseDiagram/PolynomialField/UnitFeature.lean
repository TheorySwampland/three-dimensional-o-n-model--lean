module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField.Coefficient
import Mathlib.Analysis.Complex.Exponential

/-! Squared feature norms on a unit vector, for the two parts of the
operator in embedding/polynomial.md, lines 26–51. Each word length
contributes exactly the square of its scalar coefficient. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField

open QuantumFieldTheory.SpinField.Critical.Tail

variable {X J : Type} [TopologicalSpace X] [Fintype J] {β : ℝ}

theorem monomial_sq_sum (c : J → C(X,ℝ)) (hc : ∀ x, ∑ j, (c j x)^2 = 1)
    (d : ℕ) (x : X) :
    ∑ p : Fin d → J, (∏ k, c (p k) x)^2 = 1 := by
  have h : (∏ _ : Fin d, ∑ j, (c j x)^2) =
      ∑ p : Fin d → J, ∏ k, (c (p k) x)^2 :=
    Fintype.prod_sum (fun (_ : Fin d) (j : J) => (c j x)^2)
  simpa only [hc x, Finset.prod_const_one, Finset.prod_pow] using h.symm

theorem abs_monomial_le_one (c : J → C(X,ℝ)) (hc : ∀ x, ∑ j, (c j x)^2 = 1)
    {d : ℕ} (p : Fin d → J) (x : X) : |∏ k, c (p k) x| ≤ 1 := by
  rw [← sq_le_one_iff_abs_le_one, ← monomial_sq_sum c hc d x]
  exact Finset.single_le_sum (f := fun q : Fin d → J => (∏ k, c (q k) x)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ p)

theorem weighted_feature_sq_sum (β : ℝ) (c : J → C(X,ℝ)) (hc : ∀ x, ∑ j, (c j x)^2 = 1)
    (M : ℕ) (x : X) (a : ℕ → ℝ) :
    (∑ w : Layer.Index J M, (a w.1.val * Layer.feature β c M x w)^2) =
      ∑ n ∈ Finset.range M, (a n * Layer.coefficient β n)^2 := by
  rw [Fintype.sum_sigma, Finset.sum_range]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [Layer.feature, Layer.term_apply, ← mul_assoc, mul_pow, ← Finset.mul_sum,
    monomial_sq_sum c hc, mul_one]

theorem feature_sq_sum_le (hβ : 0 < β) (c : J → C(X,ℝ)) (hc : ∀ x, ∑ j, (c j x)^2 = 1)
    (M : ℕ) (x : X) :
    (∑ w : Layer.Index J M, (Layer.feature β c M x w)^2) ≤ Real.exp β := by
  refine le_trans (le_of_eq ?_) (Real.sum_le_exp_of_nonneg hβ.le M)
  simpa only [one_mul, Layer.coefficient_sq hβ, div_eq_mul_inv, mul_comm] using
    weighted_feature_sq_sum β c hc M x (fun _ => 1)

theorem up_feature_sq_sum_le (hβ : 0 < β) (c : J → C(X,ℝ)) (hc : ∀ x, ∑ j, (c j x)^2 = 1)
    (M : ℕ) (x : X) (d : ℕ) :
    (∑ w : Layer.Index J M,
      (Layer.coefficient β w.1.val / Layer.coefficient β (w.1.val+d) *
        Layer.feature β c M x w)^2) ≤
      ∑' n : ℕ, (Layer.coefficient β n ^ 2 / Layer.coefficient β (n+d))^2 := by
  rw [weighted_feature_sq_sum β c hc M x
    (fun n => Layer.coefficient β n / Layer.coefficient β (n+d))]
  simpa only [div_mul_eq_mul_div, ← sq] using up_sum_le hβ d M

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField
end
