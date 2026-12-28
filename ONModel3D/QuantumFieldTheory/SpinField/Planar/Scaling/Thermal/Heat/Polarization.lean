module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Angle

/-! Polarization by a finite signed magnetic test on the two copies.
Averaging the two orientations of each local word replaces the doubled
charge entry by a sum of ordinary products of real cosines. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Angle

open StatisticalMechanics.PhaseDiagram XY

variable {I J : Type} {w : Charge I → ℝ} {p r : Charge I}

/-- Expectation of the three real cosines. -/
def triple (w : Charge I → ℝ) (p r x : Charge I) : ℝ :=
  (pair w (p*x) r + pair w (p/x) r)/2

/-- The signed difference with the outer word on the second copy. -/
def mixed (w : Charge I → ℝ) (p r x y : Charge I) : ℝ :=
  w x * triple w p r y - pair w x r * pair w p y

/-- The two merged words in the quadratic term have charges `x/y` and
`x*y`. Their roles are interchanged in the second term. -/
def merged (w : Charge I → ℝ) (p r x y : Charge I) : ℝ :=
  mixed w p r (x/y) (x*y) + mixed w p r (x*y) (x/y)

private theorem pair_inv (hi : ∀ x, w x⁻¹ = w x) (x r : Charge I) :
    pair w x⁻¹ r = pair w x r := by
  have h₁ : x⁻¹ * r = (x/r)⁻¹ := by rw [inv_div, div_eq_mul_inv r x, mul_comm]
  have h₂ : x⁻¹ / r = (x*r)⁻¹ := by rw [div_eq_mul_inv, mul_inv]
  rw [pair, h₁, h₂, hi, hi, add_comm, pair]

theorem vacuum (h₁ : w 1 = 1) (hi : ∀ x, w x⁻¹ = w x) :
    entry w p r 1 1 = mark w p r := by
  simp only [entry, pair, mark, div_one, one_mul, one_div, hi, h₁]
  ring

private theorem swap (hi : ∀ x, w x⁻¹ = w x) (x : Charge I) :
    entry w p r 1 x = entry w p r x 1 := by
  rw [entry, entry, one_div, hi, pair_inv hi, div_one, one_mul, mul_one]

private theorem reverse (hi : ∀ x, w x⁻¹ = w x) (x y : Charge I) :
    entry w p r x y + entry w p r x⁻¹ y⁻¹ = 2 * mixed w p r (x/y) (x*y) := by
  rw [entry, entry, show x⁻¹ / y⁻¹ = (x/y)⁻¹ by rw [inv_div_inv, inv_div],
    ← mul_inv, hi, pair_inv hi,
    mul_comm (x*y) p, mul_comm (x*y)⁻¹ p, ← div_eq_mul_inv p]
  unfold mixed triple
  unfold pair
  ring

private theorem four (hi : ∀ x, w x⁻¹ = w x) (x y : Charge I) :
    entry w p r x y + entry w p r x y⁻¹ +
      (entry w p r x⁻¹ y + entry w p r x⁻¹ y⁻¹) = 2 * merged w p r x y := by
  have h := reverse (p := p) (r := r) hi x y⁻¹
  rw [inv_inv, div_inv_eq_mul, ← div_eq_mul_inv] at h
  rw [merged]
  linarith only [h, reverse (p := p) (r := r) hi x y]

variable [Fintype J]

/-- Add the vacuum as an extra test. It fixes the constant term of the
quadratic to the actual covariance of the outer word and the heat bond. -/
theorem Positive.vary (h : Positive w p r) (h₁ : w 1 = 1) (hi : ∀ x, w x⁻¹ = w x)
    (s : J → Charge I) (c : J → ℝ) (u : ℝ) :
    0 ≤ mark w p r + 2*u * (∑ i, c i * entry w p r (s i) 1) +
      u^2 * ∑ i, c i * ∑ j, c j * entry w p r (s i) (s j) := by
  let x : Option J → Charge I := fun i => i.elim 1 s
  let a : Option J → ℝ := fun i => i.elim 1 (fun j => u * c j)
  have ht := h x a
  simp only [Fintype.sum_option, x, a, Option.elim_none, Option.elim_some, one_mul,
    vacuum h₁ hi, swap hi, mul_add, Finset.sum_add_distrib] at ht
  have hq : (∑ i, u * c i * ∑ j, u * c j * entry w p r (s i) (s j)) =
      u ^ 2 * ∑ i, c i * ∑ j, c j * entry w p r (s i) (s j) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hl : (∑ i, u * c i * entry w p r (s i) 1) = u * ∑ i, c i * entry w p r (s i) 1 := by
    simp only [mul_assoc, Finset.mul_sum]
  rw [hq, hl] at ht
  linarith only [ht]

/-- Double-angle positivity in real magnetic coordinates. Both signs of
each local charge occur with equal coefficients. The test weights themselves
may have either sign. -/
theorem Positive.cosine (h : Positive w p r) (h₁ : w 1 = 1) (hi : ∀ x, w x⁻¹ = w x)
    (s : J → Charge I) (c : J → ℝ) (u : ℝ) :
    0 ≤ 2 * mark w p r + 4*u * (∑ i, c i * mixed w p r (s i) (s i)) +
      u^2 * ∑ i, c i * ∑ j, c j * merged w p r (s i) (s j) := by
  let x (i : J × Bool) := if i.2 then s i.1 else (s i.1)⁻¹
  let a (i : J × Bool) := c i.1 / 2
  have ht := h.vary h₁ hi x a u
  have hl : (∑ i, a i * entry w p r (x i) 1) = ∑ i, c i * mixed w p r (s i) (s i) := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    have hi' := reverse (p := p) (r := r) hi (s i) 1
    rw [inv_one, div_one, mul_one] at hi'
    simp only [Fintype.sum_bool, a, x, Bool.false_eq_true, ite_false, ite_true]
    linear_combination (c i / 2) * hi'
  have hq : 2 * (∑ i, a i * ∑ j, a j * entry w p r (x i) (x j)) =
      ∑ i, c i * ∑ j, c j * merged w p r (s i) (s j) := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Fintype.sum_bool, Fintype.sum_prod_type, a, x, Bool.false_eq_true,
      ite_false, ite_true, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    linear_combination (c i * c j / 2) * four (p := p) (r := r) hi (s i) (s j)
  rw [hl] at ht
  rw [← hq]
  linarith only [ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Angle
