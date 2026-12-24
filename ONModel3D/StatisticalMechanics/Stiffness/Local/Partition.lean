module

public import ONModel3D.StatisticalMechanics.Stiffness.Local.Double
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.SignResponse
import Mathlib.Tactic.Linarith

/-! The logarithm of an Ising partition function has nonnegative second
differences in the couplings and fields jointly. On agreement sets of two
copies this gives the lattice condition, and a larger field makes the density
ratio increasing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local

open ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open QuantumFieldTheory.SpinField.Critical.AxialComparison (sign_partition_lattice)
open scoped Classical

variable {V : Type} [Fintype V]

/-- Monomials of the interaction, one for each ordered pair and each site. -/
def terms : (V × V) ⊕ V → V → ℕ
  | .inl (i, j) => Pi.single i 1 + Pi.single j 1
  | .inr i => Pi.single i 1

/-- The couplings and the field as one family of coefficients. -/
def coefficients (J : V → V → ℝ) (h : V → ℝ) : (V × V) ⊕ V → ℝ
  | .inl (i, j) => J i j
  | .inr i => h i

theorem monomial_one (i : V) (σ : V → Bool) :
    FiniteSpin.monomial (Pi.single i 1) σ = sgn (σ i) := by
  rw [FiniteSpin.monomial, Finset.prod_eq_single i]
  · simp [FiniteSpin.sign, sgn]
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

theorem part_eq (J : V → V → ℝ) (h : V → ℝ) :
    part J h = FiniteSpin.numerator Finset.univ terms (coefficients J h) 0 := by
  simp only [part, mass, hamiltonian, FiniteSpin.numerator, FiniteSpin.boltzmann,
    Fintype.sum_sum_type, Fintype.sum_prod_type, coefficients, terms, FiniteSpin.monomial_add,
    monomial_one, FiniteSpin.monomial_zero, mul_one, mul_assoc]

/-- Increasing differences of the logarithm of the partition function. -/
theorem part_mul_le {J₀ J₁ J₂ J₃ : V → V → ℝ} {h₀ h₁ h₂ h₃ : V → ℝ}
    (hJ : ∀ i j, 0 ≤ J₀ i j) (hh : ∀ i, 0 ≤ h₀ i)
    (hJ₁ : ∀ i j, J₀ i j ≤ J₁ i j) (hh₁ : ∀ i, h₀ i ≤ h₁ i)
    (hJ₂ : ∀ i j, J₀ i j ≤ J₂ i j) (hh₂ : ∀ i, h₀ i ≤ h₂ i)
    (hJ₃ : ∀ i j, J₁ i j - J₀ i j ≤ J₃ i j - J₂ i j)
    (hh₃ : ∀ i, h₁ i - h₀ i ≤ h₃ i - h₂ i) :
    part J₁ h₁ * part J₂ h₂ ≤ part J₀ h₀ * part J₃ h₃ := by
  simp only [part_eq]
  refine sign_partition_lattice terms ?_ ?_ ?_ ?_ <;> rintro (⟨i, j⟩ | i)
  exacts [hJ i j, hh i, hJ₁ i j, hh₁ i, hJ₂ i j, hh₂ i, hJ₃ i j, hh₃ i]

private theorem pair_nonneg (a b : Bool) :
    0 ≤ (1 + sgn a) * (1 + sgn b) / 2 ∧ 0 ≤ (1 - sgn a) * (1 - sgn b) / 2 := by
  cases a <;> cases b <;> norm_num [sgn]

private theorem pair_mono {a b c d : Bool} (hac : a ≤ c) (hbd : b ≤ d) :
    (1 + sgn a) * (1 + sgn b) / 2 ≤ (1 + sgn c) * (1 + sgn d) / 2 ∧
      (1 - sgn c) * (1 - sgn d) / 2 ≤ (1 - sgn a) * (1 - sgn b) / 2 := by
  revert hac hbd
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num [sgn]

private theorem pair_lattice (a b c d : Bool) :
    (1 + sgn a) * (1 + sgn b) / 2 - (1 + sgn (a ⊓ c)) * (1 + sgn (b ⊓ d)) / 2 ≤
        (1 + sgn (a ⊔ c)) * (1 + sgn (b ⊔ d)) / 2 - (1 + sgn c) * (1 + sgn d) / 2 ∧
      (1 - sgn a) * (1 - sgn b) / 2 - (1 - sgn (a ⊔ c)) * (1 - sgn (b ⊔ d)) / 2 ≤
        (1 - sgn (a ⊓ c)) * (1 - sgn (b ⊓ d)) / 2 - (1 - sgn c) * (1 - sgn d) / 2 := by
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num [sgn]

private theorem one_add_nonneg (a : Bool) : 0 ≤ 1 + sgn a := by
  cases a <;> norm_num [sgn]

variable {J : V → V → ℝ} {h k : V → ℝ} {τ ρ : V → Bool}

omit [Fintype V] in
theorem innerCoupling_nonneg (hJ : ∀ i j, 0 ≤ J i j) (τ : V → Bool) (i j : V) :
    0 ≤ innerCoupling J τ i j := mul_nonneg (hJ i j) (pair_nonneg _ _).1

omit [Fintype V] in
theorem outerCoupling_nonneg (hJ : ∀ i j, 0 ≤ J i j) (τ : V → Bool) (i j : V) :
    0 ≤ outerCoupling J τ i j := mul_nonneg (hJ i j) (pair_nonneg _ _).2

omit [Fintype V] in
theorem innerCoupling_mono (hJ : ∀ i j, 0 ≤ J i j) (ht : τ ≤ ρ) (i j : V) :
    innerCoupling J τ i j ≤ innerCoupling J ρ i j :=
  mul_le_mul_of_nonneg_left (pair_mono (ht i) (ht j)).1 (hJ i j)

omit [Fintype V] in
theorem outerCoupling_anti (hJ : ∀ i j, 0 ≤ J i j) (ht : τ ≤ ρ) (i j : V) :
    outerCoupling J ρ i j ≤ outerCoupling J τ i j :=
  mul_le_mul_of_nonneg_left (pair_mono (ht i) (ht j)).2 (hJ i j)

omit [Fintype V] in
theorem innerField_nonneg (hh : ∀ i, 0 ≤ h i) (τ : V → Bool) (i : V) : 0 ≤ innerField h τ i :=
  mul_nonneg (hh i) (one_add_nonneg _)

omit [Fintype V] in
theorem innerField_mono (hh : ∀ i, 0 ≤ h i) (ht : τ ≤ ρ) (i : V) :
    innerField h τ i ≤ innerField h ρ i :=
  mul_le_mul_of_nonneg_left (by linarith only [sgn_mono (ht i)]) (hh i)

/-- The agreement set of two copies satisfies the lattice condition. -/
theorem agreement_lattice (hJ : ∀ i j, 0 ≤ J i j) (hh : ∀ i, 0 ≤ h i) (τ ρ : V → Bool) :
    agreement J h τ * agreement J h ρ ≤ agreement J h (τ ⊓ ρ) * agreement J h (τ ⊔ ρ) := by
  have h1 : part (innerCoupling J τ) (innerField h τ) * part (innerCoupling J ρ) (innerField h ρ) ≤
      part (innerCoupling J (τ ⊓ ρ)) (innerField h (τ ⊓ ρ)) *
        part (innerCoupling J (τ ⊔ ρ)) (innerField h (τ ⊔ ρ)) := by
    refine part_mul_le (innerCoupling_nonneg hJ _) (innerField_nonneg hh _)
      (innerCoupling_mono hJ inf_le_left) (innerField_mono hh inf_le_left)
      (innerCoupling_mono hJ inf_le_right) (innerField_mono hh inf_le_right) (fun i j => ?_)
      fun i => ?_
    · simp only [innerCoupling, ← mul_sub]
      exact mul_le_mul_of_nonneg_left (pair_lattice _ _ _ _).1 (hJ i j)
    · simp only [innerField, ← mul_sub]
      refine mul_le_mul_of_nonneg_left ?_ (hh i)
      have := sgn_modular (τ i) (ρ i)
      simp only [Pi.inf_apply, Pi.sup_apply]
      linarith only [this]
  have h2 : part (outerCoupling J τ) 0 * part (outerCoupling J ρ) 0 ≤
      part (outerCoupling J (τ ⊔ ρ)) 0 * part (outerCoupling J (τ ⊓ ρ)) 0 := by
    refine part_mul_le (outerCoupling_nonneg hJ _) (fun _ => le_rfl)
      (outerCoupling_anti hJ le_sup_left) (fun _ => le_rfl)
      (outerCoupling_anti hJ le_sup_right) (fun _ => le_rfl) (fun i j => ?_)
      fun i => le_rfl
    simp only [outerCoupling, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (pair_lattice _ _ _ _).2 (hJ i j)
  simp only [agreement]
  rw [mul_mul_mul_comm, mul_mul_mul_comm (part (innerCoupling J (τ ⊓ ρ)) _),
    mul_comm (part (outerCoupling J (τ ⊓ ρ)) 0)]
  exact mul_le_mul h1 h2 (mul_pos (part_pos _ _) (part_pos _ _)).le
    (mul_pos (part_pos _ _) (part_pos _ _)).le

/-- A larger field favours larger agreement sets. -/
theorem agreement_ratio (hJ : ∀ i j, 0 ≤ J i j) (hh : ∀ i, 0 ≤ h i) (hhk : h ≤ k) :
    Monotone fun τ => agreement J k τ / agreement J h τ := by
  intro τ ρ ht
  have hk (i : V) : 0 ≤ k i := (hh i).trans (hhk i)
  have hf (τ : V → Bool) (i : V) : innerField h τ i ≤ innerField k τ i :=
    mul_le_mul_of_nonneg_right (hhk i) (one_add_nonneg _)
  have h1 : part (innerCoupling J τ) (innerField k τ) * part (innerCoupling J ρ) (innerField h ρ) ≤
      part (innerCoupling J τ) (innerField h τ) * part (innerCoupling J ρ) (innerField k ρ) := by
    refine part_mul_le (innerCoupling_nonneg hJ _) (innerField_nonneg hh _)
      (fun _ _ => le_rfl) (hf τ) (innerCoupling_mono hJ ht) (innerField_mono hh ht)
      (fun i j => by simp only [sub_self, le_refl]) fun i => ?_
    simp only [innerField, ← sub_mul]
    exact mul_le_mul_of_nonneg_left (by linarith only [sgn_mono (ht i)])
      (sub_nonneg.mpr (hhk i))
  have hz (τ : V → Bool) := (part_pos (outerCoupling J τ) 0).ne'
  simp only [agreement, mul_div_mul_right _ _ (hz _)]
  rw [div_le_div_iff₀ (part_pos _ _) (part_pos _ _), mul_comm (part (innerCoupling J ρ) _)]
  exact h1

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local
end
