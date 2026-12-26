module

public import ONModel3D.StatisticalMechanics.Cylinder.Mehler.Product
import Mathlib.Tactic

/-! Mass of the nonzero Fourier modes for unequal times and for a translated opposite layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mehler

open Finset Filter MeasureTheory ProbabilityTheory FixedCenter Restriction Rotor
open scoped ComplexConjugate
open scoped Topology Matrix NNReal Real

variable {N L : ℕ+} {r R : ℕ} {k : Mode} {τ : Momentum → ℂ}

variable {M : ℕ}

theorem half_middle (hM : r + R = 2 * M) (k : Mode) :
    half r k * half R k = half M k ^ 2 := by
  rw [half_sq, half, half, ← Real.exp_add]
  have h : (r : ℝ) + R = 2 * M := by exact_mod_cast hM
  congr 1
  linear_combination -(Shape.omega k / 2) * h

theorem root_product {J : Type} {f : J → ℝ} {a : ℝ} (hf : HasProd f (Real.exp a))
    (hp : ∀ i, 0 ≤ f i) : HasProd (fun i => √(f i)) (Real.exp (a / 2)) := by
  have h := (Real.continuous_sqrt.tendsto _).comp hf
  simp only [Function.comp_def, Real.sqrt_prod _ (fun i _ => hp i)] at h
  rw [Real.exp_half]
  exact h

theorem geometric_product (N : ℕ+) (hr : 0 < r) (hR : 0 < R) (hM : r + R = 2 * M)
    {J : Type} {j : J → Mode} (hj : Function.Bijective (signed j)) :
    HasProd (fun i => ∫ p, √(joint (half r (j i)) (half r (j i)) p *
        joint (half R (j i)) (half R (j i)) p) ∂(ν (Index N)).prod (ν (Index N)))
      (Real.exp (Shape.d N * (Shape.B M - (Shape.B r + Shape.B R) / 2))) := by
  have hm : 0 < M := by omega
  have h₁ := root_product (pair_trace N hr hj)
    (fun i => (trace_pos _ (sq_mem (half_mem hr (j i)))).le)
  have h₂ := root_product (pair_trace N hR hj)
    (fun i => (trace_pos _ (sq_mem (half_mem hR (j i)))).le)
  have h := (pair_trace N hm hj).div₀ (h₁.mul h₂)
    (mul_pos (Real.exp_pos _) (Real.exp_pos _)).ne'
  simp only [mixed_mass (Index N) (half_mem hr _) (half_mem hR _), half_middle hM]
  rw [show Shape.d N * (Shape.B M - (Shape.B r + Shape.B R) / 2) =
      Shape.d N * Shape.B M - (Shape.d N * Shape.B r / 2 + Shape.d N * Shape.B R / 2) by ring,
    Real.exp_sub, Real.exp_add]
  exact h

theorem translation_product (hr : 0 < r) (y : Square L) (g : H N) :
    HasProd (fun i : Label => ((∫ p, U (half r i.val) p.1 p.2 *
      U (half r i.val) p.1 (rotatePair g (Fock.translation y) i.val *ᵥ p.2)
      ∂(ν (Index N)).prod (ν (Index N)) : ℝ) : ℂ))
      ((Real.exp (-(Shape.d N * Shape.B r)) : ℂ) * Fock.partition r (Fock.translation y) g) :=
  affinity_product hr (Fock.translation_zero y) (Fock.translation_add y)
    (Fock.translation_norm y) g labels

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mehler
end
