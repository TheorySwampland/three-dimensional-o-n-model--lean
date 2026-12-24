module

public import ONModel3D.StatisticalMechanics.Stiffness.Local.Partition
import Mathlib.Tactic.Linarith

/-! The two Griffiths inequalities for spin monomials in nonnegative fields, in the
notation of the ordered pair energy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local

open ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open QuantumFieldTheory.SpinField.Critical.AxialComparison
open scoped Classical

variable {V : Type} [Fintype V] {J K : V → V → ℝ} {h k : V → ℝ}

theorem average_monomial (J : V → V → ℝ) (h : V → ℝ) (p : V → ℕ) :
    average J h (FiniteSpin.monomial p) =
      FiniteSpin.expectation Finset.univ terms (coefficients J h) p := by
  have hm (σ : V → Bool) : mass J h σ =
      FiniteSpin.boltzmann Finset.univ terms (coefficients J h) σ := by
    simp only [mass, hamiltonian, FiniteSpin.boltzmann, Fintype.sum_sum_type,
      Fintype.sum_prod_type, coefficients, terms, FiniteSpin.monomial_add, monomial_one, mul_assoc]
  simp only [average, FiniteSpin.expectation, part_eq, hm]
  rfl

omit [Fintype V] in
theorem coefficients_nonneg (hJ : ∀ i j, 0 ≤ J i j) (hh : ∀ i, 0 ≤ h i) :
    0 ≤ coefficients J h := by
  rintro (⟨i, j⟩ | i)
  exacts [hJ i j, hh i]

theorem average_monomial_nonneg (hJ : ∀ i j, 0 ≤ J i j) (hh : ∀ i, 0 ≤ h i) (p : V → ℕ) :
    0 ≤ average J h (FiniteSpin.monomial p) := by
  rw [average_monomial]
  exact sign_expectation_nonneg terms (coefficients_nonneg hJ hh) p

/-- Monomial means increase in all couplings and fields. -/
theorem average_monomial_mono (hJ : ∀ i j, 0 ≤ J i j) (hh : ∀ i, 0 ≤ h i)
    (hJK : ∀ i j, J i j ≤ K i j) (hhk : ∀ i, h i ≤ k i) (p : V → ℕ) :
    average J h (FiniteSpin.monomial p) ≤ average K k (FiniteSpin.monomial p) := by
  rw [average_monomial, average_monomial]
  refine sign_expectation_mono terms (coefficients_nonneg hJ hh) ?_ p
  rintro (⟨i, j⟩ | i)
  exacts [hJK i j, hhk i]

theorem cov_monomial_nonneg (hJ : ∀ i j, 0 ≤ J i j) (hh : ∀ i, 0 ≤ h i) (p q : V → ℕ) :
    0 ≤ cov J h (FiniteSpin.monomial p) (FiniteSpin.monomial q) := by
  have h1 := FiniteSpin.numerator_mul_le Finset.univ terms (coefficients J h)
    (fun e _ => coefficients_nonneg hJ hh e) p q
  have hz := FiniteSpin.partition_pos (V := V) Finset.univ terms (coefficients J h)
  have e1 : (fun σ => FiniteSpin.monomial p σ * FiniteSpin.monomial q σ) =
      FiniteSpin.monomial (p + q) := funext fun σ => (FiniteSpin.monomial_add p q σ).symm
  rw [cov, e1, average_monomial, average_monomial, average_monomial, FiniteSpin.expectation,
    FiniteSpin.expectation, FiniteSpin.expectation, sub_nonneg, div_mul_div_comm,
    div_le_div_iff₀ (mul_pos hz hz) hz]
  linarith [mul_le_mul_of_nonneg_right h1 hz.le]

theorem monomial_two (i j : V) (σ : V → Bool) :
    FiniteSpin.monomial (Pi.single i 1 + Pi.single j 1) σ = sgn (σ i) * sgn (σ j) := by
  rw [FiniteSpin.monomial_add, monomial_one, monomial_one]

theorem correlation_nonneg (hJ : ∀ i j, 0 ≤ J i j) (hh : ∀ i, 0 ≤ h i) (i j : V) :
    0 ≤ correlation J h i j := by
  have h1 := average_monomial_nonneg hJ hh (Pi.single i 1 + Pi.single j 1)
  rwa [show FiniteSpin.monomial (Pi.single i 1 + Pi.single j 1) =
    fun σ => sgn (σ i) * sgn (σ j) from funext (monomial_two i j)] at h1

theorem mean_mono_all (hJ : ∀ i j, 0 ≤ J i j) (hh : ∀ i, 0 ≤ h i)
    (hJK : ∀ i j, J i j ≤ K i j) (hhk : ∀ i, h i ≤ k i) (i : V) : mean J h i ≤ mean K k i := by
  have h1 := average_monomial_mono hJ hh hJK hhk (Pi.single i 1)
  rwa [show FiniteSpin.monomial (Pi.single i 1) = fun σ : V → Bool => sgn (σ i) from
    funext (monomial_one i)] at h1

theorem cov_one_two_nonneg (hJ : ∀ i j, 0 ≤ J i j) (hh : ∀ i, 0 ≤ h i) (i j l : V) :
    0 ≤ cov J h (fun σ => sgn (σ i)) (fun σ => sgn (σ j) * sgn (σ l)) := by
  have h1 := cov_monomial_nonneg hJ hh (Pi.single i 1) (Pi.single j 1 + Pi.single l 1)
  rwa [show FiniteSpin.monomial (Pi.single i 1) = fun σ : V → Bool => sgn (σ i) from
    funext (monomial_one i), show FiniteSpin.monomial (Pi.single j 1 + Pi.single l 1) =
    fun σ => sgn (σ j) * sgn (σ l) from funext (monomial_two j l)] at h1

theorem cov_two_two_nonneg (hJ : ∀ i j, 0 ≤ J i j) (hh : ∀ i, 0 ≤ h i) (i j l m : V) :
    0 ≤ cov J h (fun σ => sgn (σ i) * sgn (σ j)) (fun σ => sgn (σ l) * sgn (σ m)) := by
  have h1 := cov_monomial_nonneg hJ hh (Pi.single i 1 + Pi.single j 1)
    (Pi.single l 1 + Pi.single m 1)
  rwa [show FiniteSpin.monomial (Pi.single i 1 + Pi.single j 1) =
    fun σ => sgn (σ i) * sgn (σ j) from funext (monomial_two i j),
    show FiniteSpin.monomial (Pi.single l 1 + Pi.single m 1) =
    fun σ => sgn (σ l) * sgn (σ m) from funext (monomial_two l m)] at h1

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local
end
