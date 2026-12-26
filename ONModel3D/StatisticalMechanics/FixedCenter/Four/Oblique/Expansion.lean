module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Oblique.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Weak.Kernel
import Mathlib.Tactic.Ring

/-! Completing the square in the Gaussian record. The compensating
source contributes only to the linear term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Oblique

open scoped InnerProductSpace

variable {V T : Type} {N : ℕ+}

def direction (b c : Fin N) (S : Finset T) (v : S → ℝ) (t : ℝ) (i : S) : SpinSpace N :=
  EuclideanSpace.single c 1 + EuclideanSpace.single b (t * v i)

def source (b c : Fin N) (S : Finset T) (x d v : S → ℝ) (t : ℝ) (i : S) : SpinSpace N :=
  x i • direction b c S v t i - EuclideanSpace.single b (t * d i)

variable (ℓ : T → V) (b c : Fin N) (S : Finset T) (x d v : S → ℝ) (t : ℝ)

theorem inner_direction (i : S) (z : SpinSpace N) :
    ⟪direction b c S v t i, z⟫_ℝ = z c + t * v i * z b := by
  simp [direction, inner_add_left, EuclideanSpace.inner_single_left]

theorem inner_source (i : S) (z : SpinSpace N) :
    ⟪source b c S x d v t i, z⟫_ℝ = x i * (z c + t * v i * z b) - t * d i * z b := by
  simp [source, inner_sub_left, real_inner_smul_left, inner_direction,
    EuclideanSpace.inner_single_left]

theorem exponent_eq (y : V → SpinSpace N) :
    Weak.exponent S (fun i => y (ℓ i) c) x +
      (t * D ℓ b c S x d v y - t ^ 2 / 2 * R ℓ b S v y) =
      Weak.exponent S 0 x + (-(∑ i : S, ⟪direction b c S v t i, y (ℓ i)⟫_ℝ^2) / 2 +
        ∑ i : S, ⟪source b c S x d v t i, y (ℓ i)⟫_ℝ) := by
  simp only [D, R, Weak.exponent, Pi.zero_apply, inner_direction, inner_source, Finset.mul_sum,
    ← Finset.sum_neg_distrib, Finset.sum_div, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem phi_eq (y : V → SpinSpace N) :
    Noise.phi S (fun i => y (ℓ i) c) x *
      Real.exp (t * D ℓ b c S x d v y - t ^ 2 / 2 * R ℓ b S v y) =
      Noise.phi S 0 x * (Real.exp (-(∑ i : S, ⟪direction b c S v t i, y (ℓ i)⟫_ℝ^2) / 2) *
        Real.exp (∑ i : S, ⟪source b c S x d v t i, y (ℓ i)⟫_ℝ)) := by
  rw [Weak.phi_exp, Weak.phi_exp, mul_assoc, ← Real.exp_add, exponent_eq,
    Real.exp_add, Real.exp_add, mul_assoc]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Oblique
end
