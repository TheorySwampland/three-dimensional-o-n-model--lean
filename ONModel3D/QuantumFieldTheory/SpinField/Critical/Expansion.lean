module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Monomial
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Positive-coefficient expansion of a finite ferromagnetic interaction.
At every order, each oriented bond inserts two more spin coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter StatisticalMechanics.PhaseDiagram
open scoped Topology InnerProductSpace

variable {N : ℕ+} {T : Type} [Fintype T] {n : ℕ}

private theorem exp_series (r : ℝ) :
    HasSum (fun k : ℕ => r^k / (k.factorial : ℝ)) (Real.exp r) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp r

/-- Integrate the Taylor series on compact configuration space.
No pointwise sign restriction on the observable or the energy is needed. -/
theorem integral_mul_exp_nonneg {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {ρ : Measure Ω} [IsFiniteMeasure ρ]
    {X G : Ω → ℝ} (hX : Continuous X) (hG : Continuous G)
    (hm : ∀ k : ℕ, 0 ≤ ∫ η, X η * (G η)^k ∂ρ) :
    0 ≤ ∫ η, X η * Real.exp (G η) ∂ρ := by
  let term (k : ℕ) (η : Ω) := X η * ((G η)^k / (k.factorial : ℝ))
  let major (k : ℕ) (η : Ω) := ‖X η‖ * (‖G η‖^k / (k.factorial : ℝ))
  have he (η : Ω) : HasSum (fun k => major k η) (‖X η‖ * Real.exp ‖G η‖) :=
    (exp_series _).mul_left _
  have hs : HasSum (fun k => ∫ η, term k η ∂ρ) (∫ η, X η * Real.exp (G η) ∂ρ) := by
    refine hasSum_integral_of_dominated_convergence major
      (fun k => (hX.mul ((hG.pow k).div_const _)).aestronglyMeasurable)
      (fun k => Eventually.of_forall fun η => ?_)
      (Eventually.of_forall fun η => (he η).summable) ?_
      (Eventually.of_forall fun η => (exp_series _).mul_left _)
    · simp only [major, term, norm_mul, norm_div, norm_pow, Real.norm_natCast]
      exact le_rfl
    · simp_rw [fun η => (he η).tsum_eq]
      exact (hX.norm.mul hG.norm.rexp).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [← hs.tsum_eq]
  apply tsum_nonneg
  intro k
  simp only [term, ← mul_div_assoc, integral_div]
  exact div_nonneg (hm k) (by positivity)

/-- Closure of monomial positivity under multiplication by one energy
factor. The edge type may include parallel edges and self loops. -/
theorem integral_monomial_pow_nonneg {E : Type} [Fintype E]
    (u v : E → T) (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e)
    {G : (T → Spin N) → ℝ} (hG : Continuous G)
    (h : ∀ η, G η = ∑ e, J e * ⟪(η (u e)).val, (η (v e)).val⟫_ℝ)
    (k : ℕ) (l : Fin n → Fin N) (x : Fin n → T) :
    0 ≤ ∫ η, monomial l x η * G η ^ k ∂spinProduct N T := by
  induction k generalizing n with
  | zero =>
    simpa only [pow_zero, mul_one] using integral_monomial_nonneg l x
  | succ k ih =>
    let L (b : E × Fin N) : Fin (n+2) → Fin N := Fin.cons b.2 (Fin.cons b.2 l)
    let Y (b : E × Fin N) : Fin (n+2) → T := Fin.cons (u b.1) (Fin.cons (v b.1) x)
    let A (b : E × Fin N) (η : T → Spin N) :=
      J b.1 * (monomial (L b) (Y b) η * G η ^ k)
    have hi (b) : Integrable (A b) (spinProduct N T) :=
      ((continuous_monomial (L b) (Y b)).mul (hG.pow k)).integrable_of_hasCompactSupport
        (.of_compactSpace _) |>.const_mul _
    have he (η : T → Spin N) : monomial l x η * G η ^ (k+1) = ∑ b, A b η := by
      rw [pow_succ, ← mul_assoc, Fintype.sum_prod_type, h η, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [A, L, Y, monomial, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, star_trivial]
      rw [h η]
      ring
    simp_rw [he]
    rw [integral_finsetSum _ (fun b _ => hi b)]
    apply Finset.sum_nonneg
    intro b _
    unfold A
    rw [integral_const_mul]
    exact mul_nonneg (hJ _) (ih _ _)

theorem integral_monomial_exp_nonneg {E : Type} [Fintype E]
    (u v : E → T) (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e)
    {G : (T → Spin N) → ℝ} (hG : Continuous G)
    (h : ∀ η, G η = ∑ e, J e * ⟪(η (u e)).val, (η (v e)).val⟫_ℝ)
    (l : Fin n → Fin N) (x : Fin n → T) :
    0 ≤ ∫ η, monomial l x η * Real.exp (G η) ∂spinProduct N T :=
  integral_mul_exp_nonneg (continuous_monomial l x) hG
    (fun k => integral_monomial_pow_nonneg u v J hJ hG h k l x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
