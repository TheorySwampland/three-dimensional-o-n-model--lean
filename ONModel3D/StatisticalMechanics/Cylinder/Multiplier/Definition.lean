module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.CenteredMode
import Mathlib.Tactic

/-! Averaging over a cube, the Fourier power per site and the square of the centered block averages. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Multiplier

open Shape
open scoped ComplexConjugate
open Typical (cube)
open QuantumFieldTheory.SpinField.Critical.Activation (total continuous_total)
open FixedCenter.Large (prismMap)
open FixedCenter.Large.Spectrum (character)

variable {N L : ℕ+} {β ρ m t : ℝ} {r : ℕ} [NeZero r] {n : ℕ}

def symbol (L : ℕ+) (r : ℕ) [NeZero r] (n : ℕ) (p : Box L r) : ℂ :=
  ((cube n).card : ℂ)⁻¹ * ∑ y ∈ cube n, character p (prismMap (r * L.val) L.val y)

def W (L : ℕ+) (r : ℕ) [NeZero r] (n : ℕ) (p : Box L r) : ℝ :=
  Complex.normSq (symbol L r n p)

def F (N L : ℕ+) (β ρ m : ℝ) (r : ℕ) [NeZero r] (t : ℝ)
    (i : Fin N) (p : Box L r) (σ : Box L r → Spin N) : ℝ :=
  Complex.normSq (mode N L β ρ m r t i p σ) / volume L r

def U (N L : ℕ+) (β ρ m : ℝ) (r : ℕ) [NeZero r] (t : ℝ) (n : ℕ)
    (σ : Box L r → Spin N) : ℝ :=
  block (prismMap (r * L.val) L.val) n σ - 2 * magnetic N L β ρ m r t * total 0 σ +
    volume L r * magnetic N L β ρ m r t ^ 2

theorem continuous_F (β ρ m t : ℝ) (i : Fin N) (p : Box L r) :
    Continuous (F N L β ρ m r t i p) :=
  (Complex.continuous_normSq.comp (continuous_mode β ρ m t i p)).div_const _

theorem continuous_block (N L : ℕ+) (r : ℕ) [NeZero r] (n : ℕ) :
    Continuous (block (N := N) (prismMap (r * L.val) L.val) n) :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun x _ =>
    ((continuous_finsetSum _ fun y _ =>
      (continuous_axis (L := L) (r := r) i (x + prismMap (r * L.val) L.val y))).const_mul _).pow 2

theorem continuous_U (N L : ℕ+) (β ρ m : ℝ) (r : ℕ) [NeZero r] (t : ℝ) (n : ℕ) :
    Continuous (U N L β ρ m r t n) :=
  ((continuous_block N L r n).sub
    ((continuous_total (0 : Fin N) (Box L r)).const_mul _)).add continuous_const

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Multiplier
end
