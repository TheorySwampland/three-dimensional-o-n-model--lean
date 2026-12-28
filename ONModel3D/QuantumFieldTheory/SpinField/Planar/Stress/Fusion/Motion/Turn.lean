module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Motion.Similarity
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Rotating a radial word and the interior polarization

The matrix exponential puts the skew generator on an exact orthogonal
curve. The inverse rotation differentiates with the opposite sign on
the interior argument and conjugates its polarization.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.WardFlux

open Critical QFTInfra.Foundation QFTInfra.CFT Filter
open Insertion.Radial Stress.Geometry
open scoped Topology ContDiff
open Matrix
open NormedSpace (exp)


namespace Motion

/-- The skew generator of the selected spatial rotation. -/
def J (b c : Fin 3) : Tensor :=
  Matrix.single b c 1 - Matrix.single c b 1

theorem J_transpose (b c : Fin 3) : (J b c).transpose = -J b c := by
  simp [J, transpose_sub, transpose_single]

theorem J_apply (b c : Fin 3) (u : Point 2) :
    (J b c).mulVec u = u c • axis b - u b • axis c := by
  rw [J, sub_mulVec, single_mulVec_eq, single_mulVec_eq, one_mul, one_mul]
  rfl

theorem J_axis (a b c : Fin 3) :
    -((J b c).mulVec (axis a)) =
      (if a = b then axis c else 0) - (if a = c then axis b else 0) := by
  rw [J_apply, neg_sub]
  have h (d : Fin 3) : axis (d := 2) a d = if a = d then 1 else 0 := by
    simp [axis, Pi.single_apply, eq_comm]
  rw [h, h]
  simp only [ite_smul, one_smul, zero_smul]

def turn (b c : Fin 3) (t : ℝ) : Tensor := exp (t • J b c)

@[simp] theorem turn_zero (b c : Fin 3) : turn b c 0 = 1 := by
  rw [turn, zero_smul, NormedSpace.exp_zero]

theorem turn_orthogonal (b c : Fin 3) (t : ℝ) :
    (turn b c t).transpose * turn b c t = 1 := by
  rw [turn, ← Matrix.exp_transpose, transpose_smul, J_transpose, smul_neg,
    ← Matrix.exp_add_of_commute _ _ (Commute.refl (t • J b c)).neg_left,
    neg_add_cancel, NormedSpace.exp_zero]

theorem turn_deriv (b c : Fin 3) : HasDerivAt (turn b c) (J b c) 0 :=
  open scoped Matrix.Norms.Operator in
  (hasDerivAt_exp_smul_const (J b c) (0 : ℝ)).congr_deriv (by simp)

theorem transpose_turn_deriv (b c : Fin 3) :
    HasDerivAt (fun t => (turn b c t).transpose) (-J b c) 0 := by
  rw [← J_transpose]
  open scoped Matrix.Norms.Operator in
  exact (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) ℝ ℝ).toLinearMap.toContinuousLinearMap.hasFDerivAt
    |>.comp_hasDerivAt (0 : ℝ) (turn_deriv b c)

private def act (u : Point 2) : Tensor →L[ℝ] Point 2 :=
  LinearMap.toContinuousLinearMap {
    toFun A := A.mulVec u
    map_add' A B := Matrix.add_mulVec A B u
    map_smul' r A := Matrix.smul_mulVec r A u
  }

theorem turn_deriv_point (b c : Fin 3) (u : Point 2) :
    HasDerivAt (fun t => (turn b c t).mulVec u) ((J b c).mulVec u) 0 :=
  open scoped Matrix.Norms.Operator in
  (act u).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (turn_deriv b c)

theorem inverse_turn_deriv_point (b c : Fin 3) (u : Point 2) :
    HasDerivAt (fun t => (turn b c t).transpose.mulVec u) (-((J b c).mulVec u)) 0 := by
  rw [← Matrix.neg_mulVec]
  open scoped Matrix.Norms.Operator in
  exact (act u).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (transpose_turn_deriv b c)

theorem turn_deriv_frame {n : ℕ} (b c : Fin 3) (x : Config 2 n) :
    HasDerivAt (fun t => frame 1 (turn b c t) x) (angular x b c) 0 := by
  refine hasDerivAt_pi.mpr fun k => ?_
  simp only [frame, one_smul, Insertion.Radial.angular, ← J_apply]
  exact turn_deriv_point _ _ _

theorem turn_deriv_polarization (b c : Fin 3) (A : Tensor) :
    HasDerivAt (fun t => (turn b c t).transpose * A * turn b c t)
      (A * J b c - J b c * A) 0 := by
  open scoped Matrix.Norms.Operator in
  have hd := ((transpose_turn_deriv b c).mul_const A).fun_mul (turn_deriv b c)
  simpa only [turn_zero, transpose_one, one_mul, mul_one, neg_mul, sub_eq_neg_add] using! hd

end Motion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.WardFlux
end
