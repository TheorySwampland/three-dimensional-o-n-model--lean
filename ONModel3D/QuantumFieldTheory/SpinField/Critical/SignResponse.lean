module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.CouplingOrder
public import NonzeroQFT.Griffiths

/-! Apply the finite Griffiths inequalities to variable nonnegative
couplings. Monomials record repeated sites by their multiplicities.
The derivative of a normalized monomial is a sum of covariances. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.AxialComparison

open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
  (p : E → V → ℕ)

theorem sign_numerator_deriv (A d : E → ℝ) (q : V → ℕ) (s : ℝ) :
    HasDerivAt (fun t => numerator Finset.univ p (vary A d t) q)
      (∑ e, d e * numerator Finset.univ p (vary A d s) (q + p e)) s := by
  have hd (σ : V → Bool) : HasDerivAt (fun t => boltzmann Finset.univ p (vary A d t) σ)
      (boltzmann Finset.univ p (vary A d s) σ * ∑ e, d e * monomial (p e) σ) s := by
    apply HasDerivAt.exp
    refine HasDerivAt.fun_sum fun e _ => ?_
    have h : HasDerivAt (fun t => vary A d t e) (d e) s := by
      simpa only [one_mul,vary] using (((hasDerivAt_id' s).mul_const (d e)).const_add (A e))
    exact h.mul_const _
  have hv := HasDerivAt.fun_sum (u := Finset.univ) (fun σ _ =>
    (hd σ).mul_const (monomial q σ))
  refine hv.congr_deriv ?_
  simp only [numerator,Finset.mul_sum,Finset.sum_mul,monomial_add]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem sign_expectation_nonneg {A : E → ℝ} (ha : 0 ≤ A) (q : V → ℕ) :
    0 ≤ expectation Finset.univ p A q :=
  div_nonneg (numerator_nonneg _ p _ (fun e _ => ha e) q) (partition_pos _ p _).le

theorem sign_expectation_mono {A B : E → ℝ} (ha : 0 ≤ A) (hb : A ≤ B) (q : V → ℕ) :
    expectation Finset.univ p A q ≤ expectation Finset.univ p B q := by
  let d := B-A
  have hd : 0 ≤ d := sub_nonneg.mpr hb
  have h := compare_endpoints (fun s => (sign_numerator_deriv p A d q s).fun_div
    (sign_numerator_deriv p A d 0 s) (partition_pos _ p _).ne') (by
      intro s hs
      apply div_nonneg _ (sq_nonneg _)
      apply sub_nonneg.mpr
      rw [Finset.mul_sum,Finset.sum_mul]
      refine Finset.sum_le_sum fun e _ => ?_
      rw [zero_add,mul_left_comm,mul_assoc,mul_comm _ (numerator _ _ _ 0)]
      exact mul_le_mul_of_nonneg_left (numerator_mul_le _ p _
        (fun e _ => vary_nonneg ha hd hs.1 e) q (p e)) (hd e))
  simpa only [d,vary_zero,vary_one_sub,expectation] using h

theorem sign_log_deriv (A d : E → ℝ) (s : ℝ) :
    HasDerivAt (fun t => Real.log (numerator Finset.univ p (vary A d t) 0))
      (∑ e, d e * expectation Finset.univ p (vary A d s) (p e)) s := by
  have h := (sign_numerator_deriv p A d 0 s).log (partition_pos _ p _).ne'
  simpa only [zero_add,expectation,div_eq_mul_inv,Finset.sum_mul,mul_assoc] using h

theorem sign_partition_lattice {L A B U : E → ℝ} (hl : 0 ≤ L) (ha : L ≤ A) (hb : L ≤ B)
    (hu : A-L ≤ U-B) :
    numerator Finset.univ p A 0 * numerator Finset.univ p B 0 ≤
      numerator Finset.univ p L 0 * numerator Finset.univ p U 0 :=
  partition_lattice (fun k => numerator Finset.univ p k 0)
    (fun k e => expectation Finset.univ p k (p e)) (partition_pos _ p)
    (fun _ h e => sign_expectation_nonneg p h (p e))
    (fun _ _ h h' e => sign_expectation_mono p h h' (p e)) (sign_log_deriv p) hl ha hb hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.AxialComparison
end
