module

public import ONModel3D.StatisticalMechanics.Stiffness.Frozen.Mask
import Mathlib.Tactic.Ring

/-! At fixed open edges the relative spin of two configurations is constant
on every component. All such relative spins have the same total weight,
continuity/scalar-variance/finite.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Frozen

open scoped Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] {T : E → V → ℕ} {J : E → ℝ}

/-- Every open interaction has value one. -/
def Constant (T : E → V → ℕ) (o : E → Bool) (η : V → Bool) : Prop :=
  ∀ e, o e = true → monomial (T e) η = 1

omit [DecidableEq V] in
theorem pairFactor_mul (T : E → V → ℕ) (J : E → ℝ) (o : E → Bool) (σ η : V → Bool) :
    pairFactor T J o σ (multiplySpins σ η) =
      if Constant T o η then pairFactor T J o σ σ else 0 := by
  by_cases h : Constant T o η
  · rw [ite_eq_left h, pairFactor, pairFactor]
    refine Finset.prod_congr rfl fun e _ => ?_
    by_cases he : o e = true
    · rw [monomial_multiply, h e he, mul_one]
    · rw [ite_eq_right he, ite_eq_right he]
  · rw [ite_eq_right h, pairFactor]
    unfold Constant at h
    push Not at h
    obtain ⟨e,he,hn⟩ := h
    have hm := ((abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp
      (monomial_abs (T e) η)).resolve_left hn
    refine Finset.prod_eq_zero (Finset.mem_univ e) ?_
    rw [ite_eq_left he, monomial_multiply, hm, mul_neg_one, add_neg_cancel, mul_zero,
      Real.exp_zero, sub_self]

/-- The weight of a relative spin at fixed open edges. -/
def tone (T : E → V → ℕ) (J : E → ℝ) (o : E → Bool) (p : V → ℕ) (η : V → Bool) : ℝ :=
  ∑ σ : V → Bool, monomial p σ * pairFactor T J o σ (multiplySpins σ η)

theorem tone_eq (T : E → V → ℕ) (J : E → ℝ) (o : E → Bool) (p : V → ℕ) (η : V → Bool) :
    tone T J o p η = if Constant T o η then
      ∑ σ : V → Bool, monomial p σ * pairFactor T J o σ σ else 0 := by
  by_cases h : Constant T o η <;> simp [tone, pairFactor_mul, h]

theorem tone_sum (T : E → V → ℕ) (J : E → ℝ) (o : E → Bool) (p : V → ℕ) :
    (∑ η, tone T J o p η) =
      unionWeight T J p o * ((Fintype.card (V → Bool) : ℝ)^2 * cosine J ^ 2) := by
  unfold tone
  rw [unionWeight_eq, Finset.sum_comm]
  exact Finset.sum_congr rfl fun σ _ => Fintype.sum_bijective (multiplySpins σ)
    (multiplySpins_involutive σ).bijective _ _ fun _ => rfl

theorem tone_nonneg (hJ : ∀ e, 0 ≤ J e) (o : E → Bool) (p : V → ℕ) (η : V → Bool) :
    0 ≤ tone T J o p η := by
  rw [tone_eq]
  split
  next he =>
    have hc : 0 < ((Finset.univ.filter (Constant T o)).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨η, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩)
    have hn : 0 ≤ ∑ τ, tone T J o p τ := by
      rw [tone_sum]
      exact mul_nonneg (unionWeight_nonneg hJ _ _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    simp_rw [tone_eq] at hn
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at hn
    exact nonneg_of_mul_nonneg_right hn hc
  next => exact le_rfl

omit [DecidableEq V] in
theorem sum_pairFactor (T : E → V → ℕ) (J : E → ℝ) (σ τ : V → Bool) :
    (∑ o, pairFactor T J o σ τ) =
      boltzmann Finset.univ T J σ * boltzmann Finset.univ T J τ := by
  let f (e : E) (b : Bool) := if b then
    Real.exp (J e * (monomial (T e) σ + monomial (T e) τ)) - 1 else 1
  rw [show (∑ o : E → Bool, pairFactor T J o σ τ) = ∏ e, ∑ b, f e b from
    (Fintype.prod_sum f).symm]
  rw [boltzmann, boltzmann, ← Real.exp_add, ← Finset.sum_add_distrib, Real.exp_sum]
  exact Finset.prod_congr rfl fun e _ => by simp [f, mul_add]

theorem tone_test (T : E → V → ℕ) (J : E → ℝ) (p : V → ℕ) (F : (V → Bool) → ℝ) :
    (∑ o, ∑ η, F η * tone T J o p η) =
      ∑ σ : V → Bool, ∑ τ : V → Bool, F (multiplySpins σ τ) * monomial p σ *
        boltzmann Finset.univ T J σ * boltzmann Finset.univ T J τ := by
  have he (o : E → Bool) : (∑ η, F η * tone T J o p η) =
      ∑ σ : V → Bool, ∑ τ : V → Bool,
        F (multiplySpins σ τ) * monomial p σ * pairFactor T J o σ τ := by
    simp only [tone, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    refine Fintype.sum_bijective (multiplySpins σ) (multiplySpins_involutive σ).bijective
      _ _ fun η => ?_
    rw [multiplySpins_involutive σ η, mul_assoc]
  simp_rw [he]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun τ _ => by rw [← Finset.mul_sum, sum_pairFactor, ← mul_assoc]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Frozen
end
