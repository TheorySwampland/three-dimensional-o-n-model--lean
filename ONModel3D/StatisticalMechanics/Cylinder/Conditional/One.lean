module

public import ONModel3D.StatisticalMechanics.Cylinder.Conditional.Toggle
import Mathlib.Tactic

/-! Summing one sign gives its exact conditional mean with the zero-amplitude factor removed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional

open Finset
open FixedCenter.Large.Sign (flip unit)
open Sign (axis action interaction)

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] {N : ℕ+}
    {β h : ℝ} {p : Site →+ T} {c : Fin N}

open Real

theorem exp_balance (x y t b : ℝ) (hb : b = 1 ∨ b = -1) (h : x - y = 2 * b * t) :
    b * (exp x - exp y) = tanh t * (exp x + exp y) := by
  have hs (x y : ℝ) (h : x - y = 2 * t) : exp x - exp y = tanh t * (exp x + exp y) := by
    let m := (x + y) / 2
    have hx : exp x = exp m * exp t := by
      rw [← exp_add]
      exact congrArg exp (by dsimp only [m]; linarith only [h])
    have hy : exp y = exp m * exp (-t) := by
      rw [← exp_add]
      exact congrArg exp (by dsimp only [m]; linarith only [h])
    rw [hx, hy, ← mul_sub, ← mul_add, show exp t - exp (-t) = 2 * sinh t by rw [sinh_eq]; ring,
      show exp t + exp (-t) = 2 * cosh t by rw [cosh_eq]; ring, tanh_eq_sinh_div_cosh]
    have hc := cosh_pos t
    field_simp
  rcases hb with rfl | rfl
  · rw [one_mul, hs x y (by linarith only [h])]
  · rw [neg_one_mul, neg_sub, hs y x (by linarith only [h]), add_comm]

theorem mean_bit (β : ℝ) (p : Site →+ T) (h : ℝ) (i : T) (σ : T → Spin N)
    {X : (T → ℤˣ) → ℝ} (hx : ∀ ε, X (changeAt i ε) = X ε) :
    mean (action β p h) σ (fun ε => bit i ε * X ε) =
      axis σ i * mean (action β p h) σ (fun ε => response β p h i σ ε * X ε) := by
  let q ε := axis σ i * response β p h i σ ε
  let W ε := exp (action β p h (flip 0 ε σ))
  let f ε := bit i ε * X ε * W ε
  let g ε := q ε * X ε * W ε
  have he (ε) : f ε + f (changeAt i ε) = g ε + g (changeAt i ε) := by
    have hq : q (changeAt i ε) = q ε := by simp only [q, response, change_source]
    have hu : bit i ε * (W ε - W (changeAt i ε)) = q ε * (W ε + W (changeAt i ε)) := by
      dsimp only [q]
      rw [response_eq]
      exact exp_balance _ _ _ _ (FixedCenter.Large.Sign.unit_eq (ε i)) (change_action β p h i σ ε)
    dsimp only [f,g]
    rw [change_bit,hx,hq]
    linear_combination X ε * hu
  have hs := sum_congr (s₁ := univ) rfl (fun ε _ => he ε)
  rw [sum_add_distrib, sum_add_distrib, Equiv.sum_comp (changeAt i) f,
    Equiv.sum_comp (changeAt i) g] at hs
  rw [← mean_mul, mean, mean]
  simp only [← mul_assoc]
  exact congrArg (· / _) (show ∑ ε, f ε = ∑ ε, g ε by linarith only [hs])

theorem cov_bit (β : ℝ) (p : Site →+ T) (h : ℝ) (i : T) (σ : T → Spin N)
    {X : (T → ℤˣ) → ℝ} (hx : ∀ ε, X (changeAt i ε) = X ε) :
    cov (action β p h) σ X (fun ε => bit i ε * source β p h i σ ε) =
      axis σ i * cov (action β p h) σ X (weight β p h i σ) := by
  have hX := mean_bit β p h i σ (X := fun ε => source β p h i σ ε * X ε)
    (fun ε => by rw [change_source,hx])
  have h1 := mean_bit β p h i σ (change_source β p h i σ)
  rw [cov_comm, cov_comm _ _ X, cov, cov, h1]
  unfold weight
  simp only [← mul_assoc, mul_comm (response β p h i σ _) (source β p h i σ _)] at hX h1 ⊢
  rw [hX]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional
end
