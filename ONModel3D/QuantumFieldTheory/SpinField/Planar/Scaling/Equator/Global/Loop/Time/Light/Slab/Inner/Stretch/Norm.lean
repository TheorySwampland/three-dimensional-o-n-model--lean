module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Inner.Stretch.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Space.Pairing
import Mathlib.Tactic.Ring

/-! # A bound for a marked operator between two real Gram legs -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Inner.Stretch

open Matrix
open Recovery.Plane.Balance.Heat.Board
open scoped Matrix.Norms.L2Operator InnerProductSpace

variable {J : Type} [Fintype J]

/-- The complex form evaluated on real boundary vectors. -/
def quad (A : Matrix J J ℂ) (x y : J → ℝ) : ℂ :=
  ∑ i, ∑ j, A i j * ((x i * y j : ℝ) : ℂ)

private theorem quad_inner [DecidableEq J] (A : Matrix J J ℂ) (x y : J → ℝ) :
    quad A x y =
      ⟪WithLp.toLp 2 (fun i => (x i : ℂ)),
        toEuclideanCLM (𝕜 := ℂ) (n := J) A (WithLp.toLp 2 (fun i => (y i : ℂ)))⟫_ℂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, ofLp_toEuclideanCLM]
  simp only [quad, dotProduct, mulVec, Pi.star_apply,
    Complex.star_def, Complex.conj_ofReal, Finset.sum_mul, Complex.ofReal_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Opening the same real leg at both ends leaves the square of its
Euclidean norm as the unmarked boundary form. -/
theorem quad_bound [DecidableEq J] (P : Matrix J J ℝ) (hP : P.IsHermitian)
    (A : Matrix J J ℂ) (x : J → ℝ) (l : ℕ) {B : ℝ} (hB : 0 ≤ B) (ha : ‖A‖ ≤ B) :
    ‖quad ((P.map Complex.ofReal)^l * A * (P.map Complex.ofReal)^l) x x‖ ≤
      B * Space.pairing (P^(2*l)) x x := by
  let z : EuclideanSpace ℂ J := WithLp.toLp 2 (fun i => (x i : ℂ))
  let Q := (P.map Complex.ofReal)^l
  let S := toEuclideanCLM (𝕜 := ℂ) (n := J) Q
  have hQ : Q.IsHermitian :=
    (hP.map Complex.ofReal (fun u => by simp)).pow l
  have hS : S.adjoint = S := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    change star (toEuclideanCLM (𝕜 := ℂ) (n := J) Q) = toEuclideanCLM (𝕜 := ℂ) (n := J) Q
    rw [← map_star]
    exact congrArg (toEuclideanCLM (𝕜 := ℂ) (n := J)) hQ.eq
  have hpow : (P^(2*l)).map Complex.ofReal = Q*Q := by
    change Complex.ofRealHom.mapMatrix (P^(2*l)) =
      (Complex.ofRealHom.mapMatrix P)^l * (Complex.ofRealHom.mapMatrix P)^l
    rw [map_pow,two_mul,pow_add]
  have hself : ‖S z‖^2 = Space.pairing (P^(2*l)) x x := by
    have e : ⟪S z,S z⟫_ℂ = (Space.pairing (P^(2*l)) x x : ℂ) := calc
      _ = ⟪z,S (S z)⟫_ℂ := by
        simpa only [hS] using S.adjoint_inner_left (S z) z
      _ = quad ((P^(2*l)).map Complex.ofReal) x x := by
        rw [quad_inner, hpow, map_mul]
        rfl
      _ = _ := by simp only [quad, Space.pairing, Matrix.map_apply, Complex.ofReal_sum, Complex.ofReal_mul]
    rw [inner_self_eq_norm_sq_to_K] at e
    change (‖S z‖ : ℂ)^2 = _ at e
    rw [← Complex.ofReal_pow] at e
    simpa only [Complex.ofReal_re] using congrArg Complex.re e
  have hA : ‖toEuclideanCLM (𝕜 := ℂ) (n := J) A (S z)‖ ≤ B * ‖S z‖ := by
    apply (ContinuousLinearMap.opNorm_le_iff hB).1
    simpa only [l2_opNorm_toEuclideanCLM] using ha
  change ‖quad (Q*A*Q) x x‖ ≤ _
  rw [quad_inner, map_mul, map_mul]
  change ‖⟪z,S (toEuclideanCLM (𝕜 := ℂ) (n := J) A (S z))⟫_ℂ‖ ≤ _
  rw [← S.adjoint_inner_left, hS, ← hself]
  calc
    _ ≤ ‖S z‖ * ‖toEuclideanCLM (𝕜 := ℂ) (n := J) A (S z)‖ := norm_inner_le_norm _ _
    _ ≤ ‖S z‖ * (B * ‖S z‖) := mul_le_mul_of_nonneg_left hA (norm_nonneg _)
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Inner.Stretch
end
