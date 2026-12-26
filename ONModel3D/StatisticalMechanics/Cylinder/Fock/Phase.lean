module

public import ONModel3D.StatisticalMechanics.Cylinder.Fock.Euler
import Mathlib.Tactic

/-! A momentum character multiplies over occupied slots and the heat weights add in the exponent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Fock

open Finset MeasureTheory Filter Restriction Rotor
open scoped Topology Matrix

variable {N L : ℕ+} {r : ℕ} {τ : Momentum → ℂ}

def fugacity (r : ℕ) (τ : Momentum → ℂ) (k : Mode) : ℂ :=
  (Real.exp (-(r : ℝ) * (2 * Real.pi * Energy.length k)) : ℂ) * τ k.val

def weight (r : ℕ) (τ : Momentum → ℂ) (a : Occupation) : ℂ :=
  (Real.exp (-(r : ℝ) * frequency a) : ℂ) * τ (totalMomentum a)

def partition (r : ℕ) (τ : Momentum → ℂ) (g : H N) : ℂ :=
  ∏' k : Mode, (1 - fugacity r τ k • W g).det⁻¹

theorem phase_prod (h₀ : τ 0 = 1) (ha : ∀ u v, τ (u + v) = τ u * τ v) (a : Occupation) :
    (∏ k ∈ a.support, τ k.val ^ a k) = τ (totalMomentum a) := by
  have hp (k : Momentum) (n : ℕ) : τ k ^ n = τ (n • k) := by
    induction n with
    | zero => rw [pow_zero, zero_smul, h₀]
    | succ n ih => rw [pow_succ, succ_nsmul, ha, ih]
  unfold totalMomentum Finsupp.sum
  generalize a.support = s
  induction s using Finset.induction_on with
  | empty => rw [prod_empty, sum_empty, h₀]
  | @insert k s hk ih => rw [prod_insert hk, sum_insert hk, ha, hp, ih]

theorem weight_prod (h₀ : τ 0 = 1) (ha : ∀ u v, τ (u + v) = τ u * τ v) (r : ℕ)
    (a : Occupation) : (a.prod fun k n => fugacity r τ k ^ n) = weight r τ a := by
  simp only [Finsupp.prod, fugacity, mul_pow, prod_mul_distrib, ← Complex.ofReal_pow,
    ← Complex.ofReal_prod, heat_prod, phase_prod h₀ ha, weight]

theorem norm_fugacity (hn : ∀ u, ‖τ u‖ = 1) (r : ℕ) (k : Mode) :
    ‖fugacity r τ k‖ = Real.exp (-(r : ℝ) * (2 * Real.pi * Energy.length k)) := by
  rw [fugacity, norm_mul, hn, mul_one, Complex.norm_of_nonneg (Real.exp_pos _).le]

theorem norm_phase (hn : ∀ u, ‖τ u‖ = 1) (r : ℕ) (a : Occupation) :
    ‖weight r τ a‖ = Real.exp (-(r : ℝ) * frequency a) := by
  rw [weight, norm_mul, hn, mul_one, Complex.norm_of_nonneg (Real.exp_pos _).le]

theorem phase_bound (hn : ∀ u, ‖τ u‖ = 1) (r : ℕ) (a : Occupation) (g : H N) :
    ‖weight r τ a * character a g‖ ≤
      Energy.envelope N.val a * Real.exp (-(r : ℝ) * frequency a) := by
  rw [norm_mul, norm_phase hn, mul_comm]
  exact mul_le_mul_of_nonneg_right (character_bound a g) (Real.exp_pos _).le

theorem phase_product (hr : 0 < r) (h₀ : τ 0 = 1)
    (ha : ∀ u v, τ (u + v) = τ u * τ v) (hn : ∀ u, ‖τ u‖ = 1) (g : H N) :
    HasProd (fun k => (1 - fugacity r τ k • W g).det⁻¹)
      (∑' a, weight r τ a * character a g) := by
  simpa only [weight_prod h₀ ha] using
    euler (Nat.cast_pos.mpr hr) (norm_fugacity hn r) g

theorem phase_sum (hr : 0 < r) (h₀ : τ 0 = 1)
    (ha : ∀ u v, τ (u + v) = τ u * τ v) (hn : ∀ u, ‖τ u‖ = 1) (g : H N) :
    HasSum (fun a => weight r τ a * character a g) (partition r τ g) := by
  rw [partition, (phase_product hr h₀ ha hn g).tprod_eq]
  exact ((Energy.summable N.val hr).of_norm_bounded (fun a => phase_bound hn r a g)).hasSum

theorem continuous_partition (hr : 0 < r) (h₀ : τ 0 = 1)
    (ha : ∀ u v, τ (u + v) = τ u * τ v) (hn : ∀ u, ‖τ u‖ = 1) (N : ℕ+) :
    Continuous (partition (N := N) r τ) := by
  have h : partition (N := N) r τ =
      fun g => ∑' a, weight r τ a * character a g :=
    funext fun g => (phase_sum hr h₀ ha hn g).tsum_eq.symm
  rw [h]
  exact continuous_tsum (fun a => continuous_const.mul (continuous_character N a))
    (Energy.summable N.val hr) (phase_bound hn r)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Fock
end
