module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Law.Chain
public import Mathlib.Algebra.MvPolynomial.Eval

/-! Expansion of polynomial tests in monomials of the tube times.
Their values on the chain are products of factorials, one for each level. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Law

open Finset MeasureTheory Filter
open Polynomial
open scoped Classical ENNReal Topology

variable {k : ℕ}

/-- One monomial, including all levels of exponent zero in the product. -/
def powers (d : Fin k →₀ ℕ) (y : Fin k → ℝ) := ∏ i, y i ^ d i

theorem expand (P : MvPolynomial (Fin k) ℝ) (y : Fin k → ℝ) : MvPolynomial.eval y P =
    ∑ d ∈ P.support, P.coeff d * powers d y := by
  rw [MvPolynomial.eval_eq]
  refine sum_congr rfl fun d _ => congrArg (P.coeff d * ·) ?_
  exact prod_subset (subset_univ _) fun i _ hi => by
    rw [Finsupp.notMem_support_iff.mp hi, pow_zero]

theorem powers_chain (d : Fin k →₀ ℕ) : Integrable (powers d) (chain k) ∧
    ∫ y, powers d y ∂chain k = ∏ i, ((d i + 1).factorial : ℝ) := by
  refine ⟨Integrable.fintype_prod (μ := fun _ : Fin k => Weight.law)
    (f := fun i (t : ℝ) => t ^ d i) (fun i => (Weight.moment (d i)).1), ?_⟩
  unfold powers chain
  rw [integral_fintype_prod_eq_prod (E := fun _ : Fin k => ℝ) (fun i t => t ^ d i)]
  exact prod_congr rfl fun i _ => (Weight.moment _).2

theorem eval_chain (P : MvPolynomial (Fin k) ℝ) :
    Integrable (fun y => MvPolynomial.eval y P) (chain k) ∧
      ∫ y, MvPolynomial.eval y P ∂chain k = ∑ d ∈ P.support, P.coeff d * ∏ i, ((d i + 1).factorial : ℝ) := by
  simp_rw [expand]
  refine ⟨integrable_finsetSum _ fun d _ => (powers_chain d).1.const_mul _, ?_⟩
  rw [integral_finsetSum _ fun d _ => (powers_chain d).1.const_mul _]
  exact sum_congr rfl fun d _ => by rw [integral_const_mul, (powers_chain d).2]

/-- Apply a real polynomial to a polynomial of the times. -/
def compose (p : ℝ[X]) (Y : MvPolynomial (Fin k) ℝ) : MvPolynomial (Fin k) ℝ :=
  p.eval₂ MvPolynomial.C Y

theorem eval_compose (p : ℝ[X]) (Y : MvPolynomial (Fin k) ℝ) (y : Fin k → ℝ) :
    MvPolynomial.eval y (compose p Y) = p.eval (MvPolynomial.eval y Y) := by
  rw [compose, eval₂_eq_sum, eval_eq_sum]
  simp only [Polynomial.sum, map_sum, map_mul, map_pow, MvPolynomial.eval_C]

/-- The polynomial test of the empirical mean of a polynomial. -/
def test (k : ℕ) (p P : ℝ[X]) : MvPolynomial (Fin k) ℝ :=
  compose p ((∑ i : Fin k, compose P (MvPolynomial.X i)) * MvPolynomial.C (k : ℝ)⁻¹)

theorem eval_test (p P : ℝ[X]) (y : Fin k → ℝ) :
    MvPolynomial.eval y (test k p P) = p.eval (applyAvg P y) := by
  simp only [test, eval_compose, map_mul, map_sum, MvPolynomial.eval_X, MvPolynomial.eval_C,
    applyAvg, avg, div_eq_mul_inv]

theorem test_integrable (k : ℕ) (p P : ℝ[X]) :
    Integrable (fun y => p.eval (applyAvg P y)) (chain k) := by
  simpa only [eval_test] using (eval_chain (test k p P)).1

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Law
end
