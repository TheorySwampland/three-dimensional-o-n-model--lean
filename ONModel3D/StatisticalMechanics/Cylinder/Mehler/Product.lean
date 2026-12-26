module

public import ONModel3D.StatisticalMechanics.Cylinder.Mehler.Fourier
public import ONModel3D.StatisticalMechanics.Cylinder.Mehler.Sign
import Mathlib.Tactic

/-! Normalizing the determinant product and grouping its conjugate Fourier phases. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mehler

open Finset Filter MeasureTheory ProbabilityTheory FixedCenter Restriction Rotor
open scoped ComplexConjugate
open scoped Topology Matrix NNReal Real

variable {N L : ℕ+} {r R : ℕ} {k : Mode} {τ : Momentum → ℂ}

theorem signed_trace (N : ℕ+) (hr : 0 < r) :
    HasProd (fun k => trace (Axis N) (half r k ^ 2)) (Real.exp (Shape.d N * Shape.B r)) := by
  have h := Fock.phase_product (τ := fun _ => 1) hr rfl (by simp) (by simp) (1 : H N)
  rw [(Fock.phase_sum (τ := fun _ => 1) hr rfl (by simp) (by simp) (1 : H N)).tsum_eq,
    Fock.partition_one N hr] at h
  have h' : HasProd (fun k => (trace (Axis N) (half r k ^ 2) : ℂ))
      (Real.exp (Shape.d N * Shape.B r) : ℂ) := by
    simpa only [trace, half_sq, Fock.axis_card, Fock.untwisted_factor] using h
  have ht := (Complex.continuous_re.tendsto _).comp h'
  simpa only [HasProd, Function.comp_def, ← Complex.ofReal_prod, Complex.ofReal_re] using ht

theorem factor_product (hr : 0 < r) (h₀ : τ 0 = 1)
    (ha : ∀ x y, τ (x + y) = τ x * τ y) (hn : ∀ x, ‖τ x‖ = 1) (g : H N) :
    HasProd (factor r τ g) ((Real.exp (-(Shape.d N * Shape.B r)) : ℂ) * Fock.partition r τ g) := by
  have h := Fock.phase_product hr h₀ ha hn g
  rw [(Fock.phase_sum hr h₀ ha hn g).tsum_eq] at h
  have hd := ((signed_trace N hr).inv₀ (Real.exp_pos _).ne').map
    Complex.ofRealHom Complex.continuous_ofReal
  have hh : HasProd (fun k => (((trace (Axis N) (half r k ^ 2))⁻¹ : ℝ) : ℂ))
      (((Real.exp (Shape.d N * Shape.B r))⁻¹ : ℝ) : ℂ) := hd
  unfold factor
  simpa only [Real.exp_neg, div_eq_mul_inv, trace, Fock.axis_card, half_sq, inv_inv,
    Complex.ofReal_pow] using hh.mul h

theorem pair_trace (N : ℕ+) (hr : 0 < r) {J : Type} {j : J → Mode}
    (hj : Function.Bijective (signed j)) :
    HasProd (fun i => trace (Index N) (half r (j i) ^ 2))
      (Real.exp (Shape.d N * Shape.B r)) := by
  simpa only [trace, Index, Fintype.card_sum, pow_add, mul_inv, half_opposite] using
    paired_product (signed_trace N hr) hj

theorem affinity_product (hr : 0 < r) (h₀ : τ 0 = 1)
    (ha : ∀ x y, τ (x + y) = τ x * τ y) (hn : ∀ x, ‖τ x‖ = 1) (g : H N)
    {J : Type} {j : J → Mode} (hj : Function.Bijective (signed j)) :
    HasProd (fun i => ((∫ p, U (half r (j i)) p.1 p.2 *
      U (half r (j i)) p.1 (rotatePair g τ (j i) *ᵥ p.2)
      ∂(ν (Index N)).prod (ν (Index N)) : ℝ) : ℂ))
      ((Real.exp (-(Shape.d N * Shape.B r)) : ℂ) * Fock.partition r τ g) := by
  simp only [pair_affinity hr h₀ ha hn]
  exact paired_product (factor_product hr h₀ ha hn g) hj

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mehler
end
