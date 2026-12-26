module

public import ONModel3D.StatisticalMechanics.Cylinder.Mehler.Frequency
public import ONModel3D.StatisticalMechanics.Cylinder.Mehler.Determinant
import Mathlib.Tactic

/-! Twisting one real sine-cosine pair yields precisely the two opposite complex oscillator factors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mehler

open Finset Filter MeasureTheory ProbabilityTheory FixedCenter Restriction Rotor
open scoped ComplexConjugate
open scoped Topology Matrix NNReal Real

variable {N L : ℕ+} {r R : ℕ} {k : Mode} {τ : Momentum → ℂ}

abbrev Index (N : ℕ+) := Axis N ⊕ Axis N

def transverse (g : H N) : Matrix (Axis N) (Axis N) ℝ :=
  Matrix.of fun i j => g.val.val i.val j.val

theorem transverse_complex (g : H N) : (transverse g).map Complex.ofReal = Fock.W g := rfl

theorem transverse_orthogonal (g : H N) : (transverse g)ᵀ * transverse g = 1 := by
  ext i j
  apply Complex.ofReal_injective
  have h := congrArg (fun A => A i j) (Fock.W_unitary g)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fock.W_apply,
    Complex.star_def, Complex.conj_ofReal, Matrix.one_apply] at h
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, transverse, Matrix.of_apply,
    Complex.ofReal_sum, Complex.ofReal_mul, Matrix.one_apply, apply_ite Complex.ofReal,
    Complex.ofReal_one, Complex.ofReal_zero] using h

def rotatePair (g : H N) (τ : Momentum → ℂ) (k : Mode) : Matrix (Index N) (Index N) ℝ :=
  rotation (transverse g) (τ k.val)

theorem rotatePair_orthogonal (hn : ∀ x, ‖τ x‖ = 1) (g : H N) (k : Mode) :
    (rotatePair g τ k)ᵀ * rotatePair g τ k = 1 :=
  rotation_orthogonal (transverse_orthogonal g) (hn _)

theorem pair_det (h₀ : τ 0 = 1) (ha : ∀ x y, τ (x + y) = τ x * τ y)
    (hn : ∀ x, ‖τ x‖ = 1) (r : ℕ) (g : H N) (k : Mode) :
    ((1 - half r k ^ 2 • rotatePair g τ k).det : ℂ) =
      (1 - Fock.fugacity r τ k • Fock.W g).det *
        (1 - Fock.fugacity r τ (opposite k) • Fock.W g).det := by
  rw [rotatePair, det_rotation, transverse_complex, fugacity, fugacity,
    half_opposite, phase_opposite h₀ ha hn]

/-- The normalized factor for a single signed Fourier label. -/
def factor (r : ℕ) (τ : Momentum → ℂ) (g : H N) (k : Mode) : ℂ :=
  ((1 - Real.exp (-(r : ℝ) * Shape.omega k) : ℝ) : ℂ) ^ (N.val - 1) /
    (1 - Fock.fugacity r τ k • Fock.W g).det

theorem pair_affinity (hr : 0 < r) (h₀ : τ 0 = 1)
    (ha : ∀ x y, τ (x + y) = τ x * τ y) (hn : ∀ x, ‖τ x‖ = 1) (g : H N) (k : Mode) :
    ((∫ p, U (half r k) p.1 p.2 * U (half r k) p.1 (rotatePair g τ k *ᵥ p.2)
      ∂(ν (Index N)).prod (ν (Index N)) : ℝ) : ℂ) =
      factor r τ g k * factor r τ g (opposite k) := by
  rw [affinity_same (half_mem hr k) (rotatePair_orthogonal hn g k), Complex.ofReal_div,
    pair_det h₀ ha hn, half_sq, Complex.ofReal_pow, factor, factor,
    div_mul_div_comm, omega_opposite]
  change _ ^ Fintype.card (Axis N ⊕ Axis N) / _ = _
  rw [Fintype.card_sum, Fock.axis_card, pow_add]

theorem translation_affinity (hr : 0 < r) (y : Square L) (g : H N) (k : Mode) :
    ((∫ p, U (half r k) p.1 p.2 * U (half r k) p.1
      (rotatePair g (Fock.translation y) k *ᵥ p.2)
      ∂(ν (Index N)).prod (ν (Index N)) : ℝ) : ℂ) =
      factor r (Fock.translation y) g k * factor r (Fock.translation y) g (opposite k) :=
  pair_affinity hr (Fock.translation_zero y) (Fock.translation_add y)
    (Fock.translation_norm y) g k

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mehler
end
