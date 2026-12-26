module

public import ONModel3D.StatisticalMechanics.Cylinder.Ratio.Turn
import Mathlib.Tactic

/-! Finite products of amplitudes, their normalized squares and the exact mixed and twisted masses. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Ratio

open Finset Filter MeasureTheory ProbabilityTheory FixedCenter Mehler Restriction Rotor
open scoped ComplexConjugate
open scoped Topology Matrix NNReal Real

variable {N L : ℕ+} {r R M : ℕ} {S : Finset Label} {τ : Momentum → ℂ}

theorem integral_square (N : ℕ+) (S : Finset Label) (hr : 0 < r) :
    (∫ x, field r x ^ 2 ∂reference N S) = 1 := by
  simp only [field, ← prod_pow]
  rw [integral_fintype_prod_eq_prod (fun k : ↥S => fun p : Space N => amplitude r k.val p ^ 2)]
  exact prod_eq_one fun k _ => Mehler.integral_square (Index N) (half_mem hr k.val.val)

theorem mixed (N : ℕ+) (S : Finset Label) (r R : ℕ) :
    (∫ x, field r x * field R x ∂reference N S) = ∏ k ∈ S, mass N r R k := by
  simp only [field, ← prod_mul_distrib]
  rw [integral_fintype_prod_eq_prod (fun k : ↥S =>
    fun p : Space N => amplitude r k.val p * amplitude R k.val p)]
  exact prod_coe_sort S (mass N r R)

theorem twisted (S : Finset Label) (r : ℕ) (g : H N) (τ : Momentum → ℂ) :
    (∫ x, field r x * field r (turn g τ x) ∂reference N S) = ∏ k ∈ S, affinity r g τ k := by
  simp only [field, turn, ← prod_mul_distrib]
  rw [integral_fintype_prod_eq_prod (fun k : ↥S =>
    fun p : Space N => amplitude r k.val p * amplitude r k.val (rotate g τ k.val p))]
  exact prod_coe_sort S (affinity r g τ)

theorem integral_ratio (N : ℕ+) (S : Finset Label) (r R : ℕ) :
    (∫ x, field r x ^ 4 / field R x ^ 2 ∂reference N S) = ∏ k ∈ S, moment N r R k := by
  simp only [field, ← prod_pow, ← prod_div_distrib]
  rw [integral_fintype_prod_eq_prod (fun k : ↥S =>
    fun p : Space N => amplitude r k.val p ^ 4 / amplitude R k.val p ^ 2)]
  exact prod_coe_sort S (moment N r R)

theorem mass_eq (N : ℕ+) (hr : 0 < r) (hR : 0 < R) (k : Label) :
    mass N r R k =
     trace (Index N) (half r k.val * half R k.val) /
       (√(trace (Index N) (half r k.val ^ 2)) * √(trace (Index N) (half R k.val ^ 2))) := by
  unfold mass amplitude
  simp only [geometric (half_mem hr _) (half_mem hR _)]
  rw [integral_const_mul, Mehler.integral_joint _ (half_mem hr _) (half_mem hR _), mul_one]

theorem mass_limit (N : ℕ+) (hr : 0 < r) (hR : 0 < R) (hM : r + R = 2 * M) :
    Tendsto (fun S : Finset Label => ∫ x, field r x * field R x ∂reference N S)
      atTop (𝓝 (Real.exp (Shape.d N * (Shape.B M - (Shape.B r + Shape.B R) / 2)))) := by
  simp only [mixed, mass_eq N hr hR]
  have h := geometric_product N hr hR hM labels
  simp only [mixed_mass _ (half_mem hr _) (half_mem hR _)] at h
  exact h

theorem affinity_limit (hr : 0 < r) (h₀ : τ 0 = 1) (ha : ∀ x y, τ (x + y) = τ x * τ y)
    (hn : ∀ x, ‖τ x‖ = 1) (g : H N) :
    Tendsto (fun S : Finset Label =>
       ((∫ x, field r x * field r (turn g τ x) ∂reference N S : ℝ) : ℂ))
      atTop (𝓝 ((Real.exp (-(Shape.d N * Shape.B r)) : ℂ) * Fock.partition r τ g)) := by
  simp only [twisted, Complex.ofReal_prod]
  exact affinity_product hr h₀ ha hn g labels

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Ratio
end
