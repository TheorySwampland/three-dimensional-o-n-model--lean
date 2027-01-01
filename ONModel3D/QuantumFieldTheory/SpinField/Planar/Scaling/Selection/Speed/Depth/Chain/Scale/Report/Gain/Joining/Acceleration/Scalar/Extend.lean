module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Imaginary
import Mathlib.Tactic.Ring

/-! The complex-linear extension into a fixed complex target
costs at most twice the original operator norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar

open Filter
open scoped Topology

open Complex
open scoped ComplexConjugate

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 850000

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

variable [NormedSpace ℂ G] [IsScalarTower ℝ ℂ G]

def partsMap (A : E →L[ℝ] G) : Hull E →L[ℝ] G :=
  A.comp (real E) + I • A.comp (imag E)

theorem parts_apply (A : E →L[ℝ] G) (z : Hull E) :
    partsMap A z = A (real E z) + I • A (imag E z) := rfl

theorem parts_I (A : E →L[ℝ] G) (z : Hull E) : partsMap A (I • z) = I • partsMap A z := by
  rw [parts_apply,real_I,imag_I,map_neg,parts_apply,smul_add,← mul_smul,I_mul_I,
    neg_one_smul,add_comm]

def line (A : E →L[ℝ] G) : Hull E →L[ℂ] G := promote (F := Hull E) (G := G) (partsMap A) (parts_I A)

theorem line_apply (A : E →L[ℝ] G) (z : Hull E) :
    line A z = A (real E z) + I • A (imag E z) := rfl

theorem line_embed (A : E →L[ℝ] G) (x : E) : line A (embed E x) = A x := by
  rw [line_apply,real_embed,imag_embed,map_zero,smul_zero,add_zero]

theorem line_bound (A : E →L[ℝ] G) : ‖line A‖ ≤ 2 * ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg zero_le_two (norm_nonneg _)) fun z => ?_
  rw [line_apply]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_I,one_mul,two_mul,add_mul]
  exact add_le_add (A.le_opNorm_of_le (real_norm z)) (A.le_opNorm_of_le (imag_norm z))

def lifted : (E →L[ℝ] G) →L[ℝ] Hull E →L[ℂ] G :=
  LinearMap.mkContinuous
    { toFun := line
      map_add' := fun A B => ContinuousLinearMap.ext fun z => by
        change line (A+B) z = line A z + line B z
        simp only [line_apply,_root_.add_apply,smul_add]
        abel
      map_smul' := fun c A => ContinuousLinearMap.ext fun z => by
        change line (c • A) z = c • line A z
        simp only [line_apply,_root_.smul_apply,smul_add,smul_comm I c] }
    2 line_bound

theorem lifted_norm : ‖lifted (E := E) (G := G)‖ ≤ 2 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_two line_bound


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar
end
