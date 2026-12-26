module

public import ONModel3D.StatisticalMechanics.Cylinder.Mehler.Affinity
import Mathlib.Tactic

/-! Translation rotates the two real Fourier components, while the stabilizer acts on each component. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mehler

open Finset Filter MeasureTheory ProbabilityTheory FixedCenter
open scoped Topology Matrix NNReal Real

variable {I : Type} {z : ℂ}

/-- The two real coordinates are the cosine and sine components in that order. -/
def rotation (G : Matrix I I ℝ) (z : ℂ) : Matrix (I ⊕ I) (I ⊕ I) ℝ :=
  Matrix.fromBlocks (z.re • G) ((-z.im) • G) (z.im • G) (z.re • G)

variable [Fintype I]

theorem rotation_apply (G : Matrix I I ℝ) (z : ℂ) (x y : I → ℝ) :
    rotation G z *ᵥ Sum.elim x y =
      Sum.elim (z.re • (G *ᵥ x) - z.im • (G *ᵥ y)) (z.im • (G *ᵥ x) + z.re • (G *ᵥ y)) := by
  simp only [rotation, Matrix.fromBlocks_mulVec, Matrix.smul_mulVec, Matrix.neg_mulVec, neg_smul, sub_eq_add_neg]
  rfl

theorem rotation_orthogonal [DecidableEq I] {G : Matrix I I ℝ} (hG : Gᵀ * G = 1)
    (hz : ‖z‖ = 1) : (rotation G z)ᵀ * rotation G z = 1 := by
  have hn : z.re * z.re + z.im * z.im = 1 := by
    change Complex.normSq z = 1
    rw [Complex.normSq_eq_norm_sq, hz, one_pow]
  rw [rotation, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    ← Matrix.fromBlocks_one, Matrix.fromBlocks_inj]
  simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, hG,
    smul_smul, ← add_smul, hn, one_smul]
  rw [show z.re * (-z.im) + z.im * z.re = 0 by ring,
    show (-z.im) * z.re + z.re * z.im = 0 by ring,
    show (-z.im) * (-z.im) + z.re * z.re = 1 by rw [neg_mul_neg, add_comm, hn]]
  simp

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mehler
end
