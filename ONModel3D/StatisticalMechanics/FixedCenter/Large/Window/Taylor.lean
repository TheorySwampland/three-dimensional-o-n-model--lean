module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Window.Bias
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection.Visible
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Algebra.Polynomial.Derivation

/-! Visible polynomials which approximate a wave together with its first two
derivatives on the product of spheres. This passes the variance bound of
center-kernel/projection.md from polynomials to smoothed window readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Window

open Projection (Poly ev visible visible_X)

theorem exists_primitive (p : Polynomial ℝ) :
    ∃ q : Polynomial ℝ, q.derivative = p ∧ q.eval 0 = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨P, h1, h2⟩ := hp
    obtain ⟨Q, h3, h4⟩ := hq
    exact ⟨P + Q, by rw [Polynomial.derivative_add, h1, h3],
      by rw [Polynomial.eval_add, h2, h4, add_zero]⟩
  | monomial n a =>
    refine ⟨Polynomial.monomial (n+1) (a / (n+1)), ?_, ?_⟩
    · rw [Polynomial.derivative_monomial]
      congr 1
      push_cast
      field_simp
    · simp [Polynomial.eval_monomial]

/-- Integration of an error bound for the derivative. -/
theorem abs_le_of_deriv_le {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) (h0 : f 0 = 0)
    {R δ : ℝ} (hR : 0 ≤ R) (hb : ∀ x, |x| ≤ R → |f' x| ≤ δ) {x : ℝ} (hx : |x| ≤ R) :
    |f x| ≤ δ * R := by
  have hmem (y : ℝ) (hy : |y| ≤ R) : y ∈ Set.Icc (-R) R := Set.mem_Icc.mpr (abs_le.mp hy)
  have h := (convex_Icc (-R) R).norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (C := δ)
    (fun y _ => (hf y).hasDerivWithinAt) (fun y hy => hb y (abs_le.mpr (Set.mem_Icc.mp hy)))
      (hmem 0 (by rwa [abs_zero])) (hmem x hx)
  rw [h0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hb 0 (by rwa [abs_zero]))
  exact h.trans (mul_le_mul_of_nonneg_left hx hδ)

/-- One polynomial approximates the cosine with two derivatives on an interval. -/
theorem exists_cos_polynomial (R : ℝ) (hR : 1 ≤ R) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : Polynomial ℝ, ∀ x, |x| ≤ R → |q.eval x - Real.cos x| ≤ δ ∧
      |q.derivative.eval x + Real.sin x| ≤ δ ∧
        |q.derivative.derivative.eval x + Real.cos x| ≤ δ := by
  have hR0 : 0 < R := one_pos.trans_le hR
  let η := δ / R^2
  have hη : 0 < η := by positivity
  obtain ⟨r, hr⟩ := exists_polynomial_near_of_continuousOn (-R) R (fun x => -Real.cos x)
    (Real.continuous_cos.neg.continuousOn) η hη
  obtain ⟨s, hs, hs0⟩ := exists_primitive r
  obtain ⟨t, ht, ht0⟩ := exists_primitive s
  have h2 (x : ℝ) (hx : |x| ≤ R) : |r.eval x + Real.cos x| ≤ η := by
    have := (hr x (Set.mem_Icc.mpr (abs_le.mp hx))).le
    rwa [sub_neg_eq_add] at this
  have h1 (x : ℝ) (hx : |x| ≤ R) : |s.eval x + Real.sin x| ≤ η * R := by
    refine abs_le_of_deriv_le (f := fun x => s.eval x + Real.sin x)
      (f' := fun x => r.eval x + Real.cos x) (fun x => ?_) (by simp [hs0]) hR0.le h2 hx
    exact (hs ▸ s.hasDerivAt x).fun_add (Real.hasDerivAt_sin x)
  have h0 (x : ℝ) (hx : |x| ≤ R) : |(t + 1).eval x - Real.cos x| ≤ η * R * R := by
    refine abs_le_of_deriv_le (f := fun x => (t + 1).eval x - Real.cos x)
      (f' := fun x => s.eval x + Real.sin x) (fun x => ?_) (by simp [ht0]) hR0.le h1 hx
    have hd : (t + 1).derivative = s := by simp [ht]
    have := (hd ▸ (t + 1).hasDerivAt x).fun_sub (Real.hasDerivAt_cos x)
    simpa only [sub_neg_eq_add] using this
  have e0 : η * R * R = δ := by
    simp only [η]
    field_simp
  have e1 : η * R ≤ δ := by
    rw [← e0]
    exact le_mul_of_one_le_right (by positivity) hR
  have e2 : η ≤ δ := (le_mul_of_one_le_right hη.le hR).trans e1
  have hd : (t + 1).derivative = s := by simp [ht]
  exact ⟨t + 1, fun x hx => ⟨(h0 x hx).trans_eq e0, by rw [hd]; exact (h1 x hx).trans e1,
    by rw [hd, hs]; exact (h2 x hx).trans e2⟩⟩

variable {N : ℕ+} {T : Type} [Fintype T] {i j e a : Fin N}

/-- The coordinate of the spin space read by a plane coordinate. -/
def lifted (i j : Fin N) (y : T × Fin 2) : T × Fin N := (y.1, axis i j y.2)

omit [Fintype T] in
theorem lifted_injective (hij : i ≠ j) : Function.Injective (lifted (T := T) i j) := by
  rintro ⟨t, b⟩ ⟨t', b'⟩ h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  exact Prod.ext h1 (axis_injective hij h2)

variable [DecidableEq T]

/-- A vector on the plane coordinates extended by zero. -/
def carry (i j : Fin N) (g : T × Fin 2 → ℝ) (x : T × Fin N) : ℝ :=
  ∑ y, if lifted i j y = x then g y else 0

theorem sum_mul_carry (i j : Fin N) (g : T × Fin 2 → ℝ) (d : T × Fin N → ℝ) :
    ∑ x, d x * carry i j g x = ∑ y, d (lifted i j y) * g y := by
  simp only [carry, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => by
    rw [Finset.sum_ite_eq Finset.univ (lifted i j y), ite_eq_left (Finset.mem_univ _)]

theorem carry_lifted (hij : i ≠ j) (g : T × Fin 2 → ℝ) (y : T × Fin 2) :
    carry i j g (lifted i j y) = g y := by
  rw [carry, Finset.sum_eq_single y]
  · simp
  · intro z _ hz
    exact ite_eq_right fun h => hz (lifted_injective hij h)
  · simp

theorem sum_carry_sq (hij : i ≠ j) (g : T × Fin 2 → ℝ) :
    ∑ x, carry i j g x ^ 2 = ∑ y, g y ^ 2 := by
  simp only [sq]
  rw [sum_mul_carry]
  exact Finset.sum_congr rfl fun y _ => by rw [carry_lifted hij]

namespace Wave

variable (w : Wave (T × Fin 2))

/-- The phase of one cosine as a linear polynomial in the spins. -/
def form (i j : Fin N) (m : w.Index) : Poly T N :=
  ∑ y, MvPolynomial.C (w.freq m y) * MvPolynomial.X (lifted i j y) + MvPolynomial.C (w.phase m)

omit [DecidableEq T] in
theorem ev_form (m : w.Index) (σ : T → Spin N) :
    ev (w.form i j m) σ = w.angle m (plane i j σ) := by
  simp [form, ev, angle, plane, lifted]

theorem pderiv_form (m : w.Index) (x : T × Fin N) :
    MvPolynomial.pderiv x (w.form i j m) = MvPolynomial.C (carry i j (w.freq m) x) := by
  simp only [form, map_add, map_sum, MvPolynomial.pderiv_C, add_zero, Derivation.leibniz,
    MvPolynomial.pderiv_X, carry, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  exact Finset.sum_congr rfl fun y _ => by split_ifs <;> simp

/-- A polynomial applied to all phases of a wave. -/
def replace (i j : Fin N) (q : Polynomial ℝ) : Poly T N :=
  ∑ m, MvPolynomial.C (w.coeff m) * Polynomial.aeval (w.form i j m) q

omit [DecidableEq T] in
theorem ev_aeval (m : w.Index) (q : Polynomial ℝ) (σ : T → Spin N) :
    ev (Polynomial.aeval (w.form i j m) q) σ = q.eval (w.angle m (plane i j σ)) := by
  let f (x : T × Fin N) : ℝ := (σ x.1).val x.2
  have h := Polynomial.aeval_algHom_apply (MvPolynomial.aeval f : Poly T N →ₐ[ℝ] ℝ)
    (w.form i j m) q
  have he (P : Poly T N) : MvPolynomial.aeval f P = MvPolynomial.eval f P :=
    DFunLike.congr_fun (MvPolynomial.coe_aeval_eq_eval f) P
  rw [Polynomial.coe_aeval_eq_eval, he, he] at h
  rw [← ev_form]
  exact h.symm

omit [DecidableEq T] in
theorem ev_replace (q : Polynomial ℝ) (σ : T → Spin N) :
    ev (w.replace i j q) σ = ∑ m, w.coeff m * q.eval (w.angle m (plane i j σ)) := by
  rw [← Finset.sum_congr rfl fun m _ => by rw [← w.ev_aeval (i := i) (j := j) m q σ]]
  simp [replace, ev]

theorem pderiv_replace (q : Polynomial ℝ) (x : T × Fin N) :
    MvPolynomial.pderiv x (w.replace i j q) =
      ∑ m, MvPolynomial.C (w.coeff m * carry i j (w.freq m) x) *
        Polynomial.aeval (w.form i j m) q.derivative := by
  rw [replace, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.pderiv_C_mul, Derivation.map_aeval, pderiv_form, smul_eq_mul, map_mul]
  ring

/-- The wave whose coefficients carry one derivative. -/
def weighted (i j : Fin N) (x : T × Fin N) : Wave (T × Fin 2) :=
  { w with coeff := fun m => w.coeff m * carry i j (w.freq m) x }

theorem pderiv_replace_eq (q : Polynomial ℝ) (x : T × Fin N) :
    MvPolynomial.pderiv x (w.replace i j q) = (w.weighted i j x).replace i j q.derivative :=
  w.pderiv_replace q x

theorem replace_visible (hei : e ≠ i) (hej : e ≠ j) (hai : a ≠ i) (haj : a ≠ j)
    (q : Polynomial ℝ) : w.replace i j q ∈ visible T e a := by
  have h0 (k : Fin N) (hki : k ≠ i) (hkj : k ≠ j) (t : T) (m : w.Index) :
      carry i j (w.freq m) (t, k) = 0 := by
    refine Finset.sum_eq_zero fun y _ => ite_eq_right fun h => ?_
    have h1 := (Prod.mk.inj h).2
    rcases axis_mem i j y.2 with h2 | h2
    · exact hki (h1.symm.trans h2)
    · exact hkj (h1.symm.trans h2)
  intro t
  constructor <;> rw [pderiv_replace] <;> refine Finset.sum_eq_zero fun m _ => ?_
  · rw [h0 e hei hej, mul_zero, map_zero, zero_mul]
  · rw [h0 a hai haj, mul_zero, map_zero, zero_mul]

end Wave

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Window
end
