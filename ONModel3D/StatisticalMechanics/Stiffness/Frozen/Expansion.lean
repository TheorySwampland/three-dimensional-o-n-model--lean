module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import NonzeroQFT.Griffiths
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Binary edge weights of a finite Ising model with arbitrary couplings.
Each interaction is a spin monomial. The partition sum with an inserted
monomial is a sum over the edge sets whose product cancels the insertion,
continuity/scalar-variance/finite.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Frozen

open scoped Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] {T : E → V → ℕ} {J : E → ℝ}

/-- The hyperbolic weight of an edge set. -/
def mass (J : E → ℝ) (D : E → Bool) : ℝ := ∏ e, if D e then Real.tanh (J e) else 1

/-- The product of the interaction monomials of an edge set. -/
def character (T : E → V → ℕ) (D : E → Bool) (η : V → Bool) : ℝ :=
  ∏ e, if D e then monomial (T e) η else 1

/-- The edge set cancels the inserted monomial in every configuration. -/
def Allowed (T : E → V → ℕ) (p : V → ℕ) (D : E → Bool) : Prop :=
  ∀ η, monomial p η * character T D η = 1

theorem tanh_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ Real.tanh t := by
  rw [Real.tanh_eq]
  exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))) (by positivity)

theorem mass_nonneg (hJ : ∀ e, 0 ≤ J e) (D : E → Bool) : 0 ≤ mass J D :=
  Finset.prod_nonneg fun e _ => ite_nonneg (tanh_nonneg (hJ e)) zero_le_one

omit [DecidableEq V] in
theorem character_multiply (D : E → Bool) (σ τ : V → Bool) :
    character T D (multiplySpins σ τ) = character T D σ * character T D τ := by
  rw [character, character, character, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun e _ => by split <;> simp [monomial_multiply]

theorem sum_character (T : E → V → ℕ) (p : V → ℕ) (D : E → Bool) :
    (∑ η, monomial p η * character T D η) =
      if Allowed T p D then (Fintype.card (V → Bool) : ℝ) else 0 := by
  by_cases h : Allowed T p D
  · rw [ite_eq_left h]
    simp only [h _, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [ite_eq_right h]
  obtain ⟨σ,hσ⟩ := not_forall.mp h
  let f (τ : V → Bool) := monomial p τ * character T D τ
  have he : f σ * (∑ τ, f τ) = ∑ τ, f τ := by
    rw [Finset.mul_sum]
    refine Fintype.sum_bijective (multiplySpins σ) (multiplySpins_involutive σ).bijective
      _ _ (fun τ => ?_)
    rw [show f (multiplySpins σ τ) = f σ * f τ by
      unfold f
      rw [monomial_multiply, character_multiply]
      ac_rfl]
  exact (mul_eq_zero.mp (show (f σ - 1) * (∑ τ, f τ) = 0 by
    rw [sub_mul, he, one_mul, sub_self])).resolve_left (sub_ne_zero.mpr hσ)

/-- The product of the cosine factors. -/
def cosine (J : E → ℝ) : ℝ := ∏ e, Real.cosh (J e)

theorem cosine_pos (J : E → ℝ) : 0 < cosine J := Finset.prod_pos fun _ _ => Real.cosh_pos _

/-- The mass of the closed edge sets. -/
def closed (T : E → V → ℕ) (J : E → ℝ) : ℝ :=
  numerator Finset.univ T J 0 / (cosine J * (Fintype.card (V → Bool) : ℝ))

theorem closed_pos (T : E → V → ℕ) (J : E → ℝ) : 0 < closed T J :=
  div_pos (partition_pos _ _ _) (mul_pos (cosine_pos J) (Nat.cast_pos.mpr Fintype.card_pos))

omit [DecidableEq V] in
theorem expand (T : E → V → ℕ) (J : E → ℝ) (η : V → Bool) :
    boltzmann Finset.univ T J η = cosine J * ∑ D, mass J D * character T D η := by
  let w (e : E) (b : Bool) := if b then Real.tanh (J e) * monomial (T e) η else 1
  have h (e : E) : Real.exp (J e * monomial (T e) η) = Real.cosh (J e) * ∑ b, w e b := by
    rw [exp_mul_monomial, Fintype.sum_bool]
    simp only [w, ↓reduceIte, Bool.false_eq_true, Real.tanh_eq_sinh_div_cosh]
    have hβ := Real.cosh_pos (J e)
    field_simp
    ring
  rw [boltzmann, Real.exp_sum]
  simp_rw [h]
  rw [Finset.prod_mul_distrib, Fintype.prod_sum w]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun D _ => ?_)
  rw [mass, character, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun e _ => by by_cases he : D e = true <;> simp [w, he]

theorem sum_allowed (T : E → V → ℕ) (J : E → ℝ) (p : V → ℕ) :
    (∑ D with Allowed T p D, mass J D) = closed T J * expectation Finset.univ T J p := by
  have hn : numerator Finset.univ T J p =
      (cosine J * (Fintype.card (V → Bool) : ℝ)) * ∑ D with Allowed T p D, mass J D := by
    calc
      _ = cosine J * ∑ η, ∑ D, mass J D * (monomial p η * character T D η) := by
        rw [numerator, Finset.mul_sum]
        refine Finset.sum_congr rfl fun η _ => ?_
        rw [expand, mul_assoc, Finset.sum_mul]
        exact congrArg (cosine J * ·) (Finset.sum_congr rfl fun D _ => by ring)
      _ = _ := by
        rw [Finset.sum_comm, mul_assoc, Finset.sum_filter]
        conv_rhs => rhs; rw [Finset.mul_sum]
        refine congrArg (cosine J * ·) (Finset.sum_congr rfl fun D _ => ?_)
        rw [← Finset.mul_sum, sum_character]
        by_cases h : Allowed T p D <;> simp [h, mul_comm]
  have hz := partition_pos Finset.univ T J
  have hc : 0 < cosine J * (Fintype.card (V → Bool) : ℝ) :=
    mul_pos (cosine_pos J) (Nat.cast_pos.mpr Fintype.card_pos)
  rw [closed, expectation, div_mul_div_comm, mul_comm _ (numerator _ _ _ p),
    mul_div_mul_right _ _ hz.ne', hn, mul_div_cancel_left₀ _ hc.ne']

theorem expectation_zero (T : E → V → ℕ) (J : E → ℝ) :
    expectation Finset.univ T J 0 = 1 := div_self (partition_pos _ _ _).ne'

theorem sum_closed (T : E → V → ℕ) (J : E → ℝ) :
    (∑ D with Allowed T 0 D, mass J D) = closed T J := by
  rw [sum_allowed, expectation_zero, mul_one]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Frozen
end
