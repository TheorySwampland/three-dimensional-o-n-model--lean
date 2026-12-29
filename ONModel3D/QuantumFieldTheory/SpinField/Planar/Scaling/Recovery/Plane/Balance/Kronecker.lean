module

public import Mathlib.Analysis.Matrix.Order
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Ring

/-! Order, square roots and contractions for real Kronecker products. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator Kronecker

variable {I J : Type*}

/-- The Kronecker product preserves nonnegativity in the matrix order. -/
theorem kron_nonneg {X : Matrix I I ℝ} {Y : Matrix J J ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    0 ≤ X ⊗ₖ Y :=
  (hX.posSemidef.kronecker hY.posSemidef).nonneg

/-- The Kronecker product is monotone on pairs of nonnegative matrices. -/
theorem kron_mono {X X' : Matrix I I ℝ} {Y Y' : Matrix J J ℝ}
    (hX : 0 ≤ X) (hXX' : X ≤ X') (hY : 0 ≤ Y) (hYY' : Y ≤ Y') :
    X ⊗ₖ Y ≤ X' ⊗ₖ Y' := by
  have he : X' ⊗ₖ Y' - X ⊗ₖ Y = (X' - X) ⊗ₖ Y' + X ⊗ₖ (Y' - Y) := by
    ext i j
    simp only [Matrix.sub_apply,Matrix.add_apply,kroneckerMap_apply]
    ring
  rw [← sub_nonneg,he]
  exact add_nonneg (kron_nonneg (sub_nonneg.mpr hXX') (hY.trans hYY'))
    (kron_nonneg hX (sub_nonneg.mpr hYY'))

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- The positive square root commutes with real Kronecker products. -/
theorem sqrt_kron {X : Matrix I I ℝ} {Y : Matrix J J ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    CFC.sqrt (X ⊗ₖ Y) = CFC.sqrt X ⊗ₖ CFC.sqrt Y := by
  refine CFC.sqrt_unique ?_ (kron_nonneg (CFC.sqrt_nonneg X) (CFC.sqrt_nonneg Y))
  rw [← mul_kronecker_mul,CFC.sqrt_mul_sqrt_self X hX,CFC.sqrt_mul_sqrt_self Y hY]

omit [Fintype J] [DecidableEq J] in
private theorem gram_le_one_iff (A : Matrix I I ℝ) : Aᴴ * A ≤ 1 ↔ ‖A‖ ≤ 1 := by
  let T := toEuclideanCLM (𝕜 := ℝ) (n := I) A
  have hmap : toEuclideanCLM (𝕜 := ℝ) (n := I) (1 - Aᴴ * A) = 1 - T.adjoint * T := by
    rw [← star_eq_conjTranspose,map_sub,map_one,map_mul,map_star,ContinuousLinearMap.star_eq_adjoint]
  have htest (x : EuclideanSpace ℝ I) :
      0 ≤ star x.ofLp ⬝ᵥ ((1 - Aᴴ * A) *ᵥ x.ofLp) ↔ ‖T x‖ ≤ ‖x‖ := by
    rw [dotProduct_comm (star x.ofLp),← Matrix.ofLp_toEuclideanCLM,
      ← EuclideanSpace.inner_eq_star_dotProduct,hmap]
    change 0 ≤ inner ℝ x (x - T.adjoint (T x)) ↔ ‖T x‖ ≤ ‖x‖
    rw [inner_sub_right,ContinuousLinearMap.adjoint_inner_right]
    simp only [real_inner_self_eq_norm_sq,sub_nonneg]
    exact sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)
  rw [Matrix.le_iff,Matrix.posSemidef_iff_dotProduct_mulVec,← Matrix.l2_opNorm_toEuclideanCLM]
  constructor
  · intro h
    exact T.opNorm_le_bound zero_le_one fun x => by
      simpa only [one_mul] using (htest x).mp (h.2 x.ofLp)
  · intro h
    refine ⟨isHermitian_one.sub (isHermitian_conjTranspose_mul_self A),fun x => ?_⟩
    let y : EuclideanSpace ℝ I := WithLp.toLp 2 x
    exact (htest y).mpr ((T.le_opNorm y).trans (mul_le_of_le_one_left (norm_nonneg _) h))

/-- The Kronecker product of two real contractions is a contraction. -/
theorem kron_contraction {X : Matrix I I ℝ} {Y : Matrix J J ℝ}
    (hX : ‖X‖ ≤ 1) (hY : ‖Y‖ ≤ 1) : ‖X ⊗ₖ Y‖ ≤ 1 := by
  apply (gram_le_one_iff _).mp
  rw [conjTranspose_kronecker,← mul_kronecker_mul]
  exact (kron_mono (posSemidef_conjTranspose_mul_self X).nonneg ((gram_le_one_iff X).mpr hX)
    (posSemidef_conjTranspose_mul_self Y).nonneg ((gram_le_one_iff Y).mpr hY)).trans_eq
      one_kronecker_one

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance
end
