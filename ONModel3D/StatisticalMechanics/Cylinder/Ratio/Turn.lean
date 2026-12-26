module

public import ONModel3D.StatisticalMechanics.Cylinder.Ratio.Definition
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.NormalRotation
import Mathlib.Tactic

/-! Orthogonal changes of the second layer preserve the Gaussian reference. Inversion reverses both the stabilizer action and the Fourier phase. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Ratio

open Finset Filter MeasureTheory ProbabilityTheory FixedCenter Mehler Restriction Rotor
open scoped ComplexConjugate
open scoped Topology Matrix NNReal Real

variable {N L : ℕ+} {r R M : ℕ} {S : Finset Label} {τ : Momentum → ℂ}

open scoped InnerProductSpace

theorem orthogonal {I : Type} [Fintype I] [DecidableEq I] {Q : Matrix I I ℝ} (hQ : Qᵀ * Q = 1) :
    MeasurePreserving Q.mulVec (ν I) (ν I) := by
  have h (x y : EuclideanSpace ℝ I) : ⟪Q.toEuclideanLin x, Q.toEuclideanLin y⟫_ℝ = ⟪x,y⟫_ℝ := by
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    congr 1
    apply PiLp.ext
    intro i
    change (Qᵀ *ᵥ Q *ᵥ (fun j => y j)) i = y i
    rw [Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]
  exact PhaseDiagram.Quenched.measurePreserving_normalRotation
    ((Q.toEuclideanLin.isometryOfInner h).toLinearIsometryEquiv rfl)

theorem rotate_preserving (g : H N) (hn : ∀ x, ‖τ x‖ = 1) (k : Label) :
    MeasurePreserving (rotate g τ k) (base N) (base N) :=
  (MeasurePreserving.id _).prod (orthogonal (rotatePair_orthogonal hn g k.val))

theorem turn_preserving (S : Finset Label) (g : H N) (hn : ∀ x, ‖τ x‖ = 1) :
    MeasurePreserving (turn g τ) (reference N S) (reference N S) :=
  measurePreserving_pi _ _ fun k => rotate_preserving g hn k.val

theorem transverse_inv (g : H N) : transverse g⁻¹ = (transverse g)ᵀ := rfl

theorem rotatePair_inv (g : H N) (τ : Momentum → ℂ) (k : Mode) :
    rotatePair g⁻¹ (fun p => conj (τ p)) k = (rotatePair g τ k)ᵀ := by
  simp only [rotatePair, Mehler.rotation, transverse_inv, Matrix.fromBlocks_transpose,
    Matrix.transpose_smul,
    Complex.conj_re, Complex.conj_im, neg_neg]

theorem rotate_inverse (g : H N) (hn : ∀ x, ‖τ x‖ = 1) (k : Label) (p : Space N) :
    rotate g⁻¹ (fun x => conj (τ x)) k (rotate g τ k p) = p := by
  simp only [rotate, rotatePair_inv, Matrix.mulVec_mulVec, rotatePair_orthogonal hn,
    Matrix.one_mulVec]

theorem turn_inverse (g : H N) (hn : ∀ x, ‖τ x‖ = 1) (x : Block N S) :
    turn g⁻¹ (fun p => conj (τ p)) (turn g τ x) = x :=
  funext fun k => rotate_inverse g hn k.val (x k)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Ratio
end
