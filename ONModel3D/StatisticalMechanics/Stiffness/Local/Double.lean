module

public import ONModel3D.StatisticalMechanics.Stiffness.Local.Observable
import Mathlib.Tactic.Linarith

/-! Two independent copies of a finite Ising model with the same couplings and
field. Fix the set `B` where the copies agree. On `B` the common sign sees
doubled couplings and a doubled field, off `B` the first sign sees doubled
couplings and no field, and the two sides decouple. This writes the truncated
two-point function as an average over `B` of zero-field correlations off `B`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local

open ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS
open scoped Classical

variable {V : Type*} [Fintype V] {J : V → V → ℝ} {h : V → ℝ}

/-- The product of two assignments of signs. -/
def times (σ τ : V → Bool) : V → Bool := fun i => !(xor (σ i) (τ i))

omit [Fintype V] in
theorem times_involutive (σ : V → Bool) : Function.Involutive (times σ) := by
  intro τ
  funext i
  simp only [times]
  cases σ i <;> cases τ i <;> rfl

omit [Fintype V] in
theorem sgn_times (σ τ : V → Bool) (i : V) : sgn (times σ τ i) = sgn (σ i) * sgn (τ i) := by
  simp only [times]
  cases σ i <;> cases τ i <;> norm_num [sgn]

/-- Couplings on the set where the copies agree. -/
def innerCoupling (J : V → V → ℝ) (τ : V → Bool) (i j : V) : ℝ :=
  J i j * ((1 + sgn (τ i)) * (1 + sgn (τ j)) / 2)

/-- Couplings on the set where the copies differ. -/
def outerCoupling (J : V → V → ℝ) (τ : V → Bool) (i j : V) : ℝ :=
  J i j * ((1 - sgn (τ i)) * (1 - sgn (τ j)) / 2)

/-- The field on the set where the copies agree. -/
def innerField (h : V → ℝ) (τ : V → Bool) (i : V) : ℝ := h i * (1 + sgn (τ i))

theorem mass_mul_times (J : V → V → ℝ) (h : V → ℝ) (σ τ : V → Bool) :
    mass J h σ * mass J h (times σ τ) =
      mass (innerCoupling J τ + outerCoupling J τ) (innerField h τ) σ := by
  simp only [mass, hamiltonian, ← Real.exp_add, sgn_times]
  refine congrArg Real.exp ?_
  rw [add_add_add_comm]
  simp only [← Finset.sum_add_distrib, innerCoupling, outerCoupling, innerField, Pi.add_apply]
  refine Finset.sum_congr rfl fun i _ => congrArg₂ (fun a b : ℝ => a + b)
    (Finset.sum_congr rfl fun j _ => ?_) ?_ <;> ring

/-- Swap the values of two assignments off the set of positive signs of `τ`. -/
def swap (τ : V → Bool) : ((V → Bool) × (V → Bool)) ≃ ((V → Bool) × (V → Bool)) where
  toFun p := (fun i => if τ i then p.1 i else p.2 i, fun i => if τ i then p.2 i else p.1 i)
  invFun p := (fun i => if τ i then p.1 i else p.2 i, fun i => if τ i then p.2 i else p.1 i)
  left_inv p := by ext i <;> by_cases hi : τ i <;> simp [hi]
  right_inv p := by ext i <;> by_cases hi : τ i <;> simp [hi]

theorem mass_swap (J : V → V → ℝ) (h : V → ℝ) (τ : V → Bool)
    (p : (V → Bool) × (V → Bool)) :
    mass (innerCoupling J τ) (innerField h τ) (swap τ p).1 *
      mass (outerCoupling J τ) 0 (swap τ p).2 =
    mass (innerCoupling J τ + outerCoupling J τ) (innerField h τ) p.1 := by
  simp only [mass, hamiltonian, ← Real.exp_add]
  refine congrArg Real.exp ?_
  rw [add_add_add_comm]
  simp only [← Finset.sum_add_distrib, Pi.add_apply, Pi.zero_apply, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun i _ => congrArg₂ (fun a b : ℝ => a + b)
    (Finset.sum_congr rfl fun j _ => ?_) ?_
  · simp only [innerCoupling, outerCoupling, swap, Equiv.coe_fn_mk]
    cases hi : τ i <;> cases hj : τ j <;> simp [sgn]
  · simp only [innerField, swap, Equiv.coe_fn_mk]
    cases hi : τ i <;> simp [sgn]

/-- An observable of the spins off `B` decouples from the spins on `B`. -/
theorem sum_split (J : V → V → ℝ) (h : V → ℝ) (τ : V → Bool) {f : (V → Bool) → ℝ}
    (hf : DependsOn f {i | τ i = false}) :
    Fintype.card (V → Bool) * ∑ σ, mass (innerCoupling J τ + outerCoupling J τ)
      (innerField h τ) σ * f σ =
    part (innerCoupling J τ) (innerField h τ) * ∑ σ, mass (outerCoupling J τ) 0 σ * f σ := by
  have he : ∑ p : (V → Bool) × (V → Bool),
      mass (innerCoupling J τ) (innerField h τ) p.1 * (mass (outerCoupling J τ) 0 p.2 * f p.2) =
      ∑ p : (V → Bool) × (V → Bool),
        mass (innerCoupling J τ + outerCoupling J τ) (innerField h τ) p.1 * f p.1 := by
    rw [← (swap τ).sum_comp]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← mul_assoc, mass_swap, hf fun i hi => ?_]
    change τ i = false at hi
    simp [swap, hi]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at he
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum] at he
  rw [part, Finset.sum_mul]
  exact he.symm

/-- The weight of the set where two independent copies agree. -/
def agreement (J : V → V → ℝ) (h : V → ℝ) (τ : V → Bool) : ℝ :=
  part (innerCoupling J τ) (innerField h τ) * part (outerCoupling J τ) 0

/-- The zero-field correlation at two points where the copies differ. -/
def difference (J : V → V → ℝ) (i j : V) (τ : V → Bool) : ℝ :=
  (1 - sgn (τ i)) * (1 - sgn (τ j)) * correlation (outerCoupling J τ) 0 i j

theorem agreement_pos (J : V → V → ℝ) (h : V → ℝ) (τ : V → Bool) : 0 < agreement J h τ :=
  mul_pos (part_pos _ _) (part_pos _ _)

theorem sum_double (J : V → V → ℝ) (h : V → ℝ) (F : (V → Bool) → (V → Bool) → ℝ) :
    ∑ σ, ∑ ρ, mass J h σ * mass J h ρ * F σ ρ =
      ∑ τ, ∑ σ, mass (innerCoupling J τ + outerCoupling J τ) (innerField h τ) σ *
        F σ (times σ τ) := by
  rw [Finset.sum_comm (γ := V → Bool) (f := fun τ σ => mass (innerCoupling J τ +
    outerCoupling J τ) (innerField h τ) σ * F σ (times σ τ))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Fintype.sum_bijective (times σ) (times_involutive σ).bijective _ _ fun _ => rfl]
  exact Finset.sum_congr rfl fun τ _ => by rw [mass_mul_times]

theorem sum_agreement (J : V → V → ℝ) (h : V → ℝ) :
    ∑ τ, agreement J h τ = Fintype.card (V → Bool) * part J h ^ 2 := by
  have h1 := sum_double J h fun _ _ => 1
  simp only [mul_one, ← Finset.mul_sum, ← Finset.sum_mul] at h1
  change part J h * part J h = _ at h1
  rw [sq, h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have h2 := sum_split J h τ (f := fun _ => 1) fun _ _ _ => rfl
  simp only [mul_one] at h2
  exact h2.symm

theorem sum_agreement_mul (J : V → V → ℝ) (h : V → ℝ) (i j : V) :
    ∑ τ, agreement J h τ * difference J i j τ =
      2 * (Fintype.card (V → Bool) * part J h ^ 2) * truncated J h i j := by
  have h1 := sum_double J h fun σ ρ =>
    (sgn (σ i) - sgn (ρ i)) * (sgn (σ j) - sgn (ρ j))
  have h2 : ∑ σ, ∑ ρ, mass J h σ * mass J h ρ *
      ((sgn (σ i) - sgn (ρ i)) * (sgn (σ j) - sgn (ρ j))) =
      2 * part J h ^ 2 * truncated J h i j := by
    have hz := (part_pos J h).ne'
    have hc := average_mul_part J h (fun σ => sgn (σ i) * sgn (σ j))
    have hi := average_mul_part J h (fun σ => sgn (σ i))
    have hj := average_mul_part J h (fun σ => sgn (σ j))
    have e (σ ρ : V → Bool) : mass J h σ * mass J h ρ *
        ((sgn (σ i) - sgn (ρ i)) * (sgn (σ j) - sgn (ρ j))) =
        (mass J h σ * (sgn (σ i) * sgn (σ j))) * mass J h ρ -
        (mass J h σ * sgn (σ i)) * (mass J h ρ * sgn (ρ j)) -
        (mass J h σ * sgn (σ j)) * (mass J h ρ * sgn (ρ i)) +
        mass J h σ * (mass J h ρ * (sgn (ρ i) * sgn (ρ j))) := by ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, ← hc, ← hi, ← hj, truncated, correlation, mean]
    change _ * part J h - _ - _ + part J h * _ = _
    ring
  rw [show 2 * (Fintype.card (V → Bool) * part J h ^ 2) * truncated J h i j =
    Fintype.card (V → Bool) * (2 * part J h ^ 2 * truncated J h i j) by ring, ← h2, h1,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  by_cases hb : τ i = false ∧ τ j = false
  · have h3 := sum_split J h τ (f := fun σ => sgn (σ i) * sgn (σ j)) fun σ ρ he => by
      simp only [he i hb.1, he j hb.2]
    have h4 := average_mul_part (outerCoupling J τ) 0 fun σ => sgn (σ i) * sgn (σ j)
    rw [← h4] at h3
    have e (a b c : ℝ) :
        c * ((a - a * -1) * (b - b * -1)) = 4 * (c * (a * b)) := by ring
    simp only [sgn_times, hb.1, hb.2, difference, agreement, show sgn false = -1 from rfl, e,
      ← Finset.mul_sum]
    rw [mul_left_comm (Fintype.card (V → Bool) : ℝ), h3]
    simp only [correlation]
    ring
  · have h5 (σ : V → Bool) :
        (sgn (σ i) - sgn (times σ τ i)) * (sgn (σ j) - sgn (times σ τ j)) = 0 := by
      simp only [sgn_times]
      revert hb
      cases τ i <;> cases τ j <;> simp [sgn]
    have h6 : (1 - sgn (τ i)) * (1 - sgn (τ j)) = 0 := by
      revert hb
      cases τ i <;> cases τ j <;> simp [sgn]
    simp only [h5, difference, h6, mul_zero, zero_mul, Finset.sum_const_zero]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local
end
