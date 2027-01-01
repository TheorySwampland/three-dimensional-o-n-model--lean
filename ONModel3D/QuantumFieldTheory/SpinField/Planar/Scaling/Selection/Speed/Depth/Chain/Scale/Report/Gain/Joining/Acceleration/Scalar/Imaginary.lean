module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Complete
public import Mathlib.Analysis.RCLike.Basic

/-! A real-linear map is complex-linear as soon as it
respects multiplication by the imaginary unit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar

open Filter
open scoped Topology

open Complex
open scoped ComplexConjugate

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem real_I (z : Hull E) : real E (I • z) = -imag E z := by
  refine dual_ext fun f => ?_
  rw [map_neg,read_real,read_imag]
  change (I * z.val f).re = _
  simp

theorem imag_I (z : Hull E) : imag E (I • z) = real E z := by
  refine dual_ext fun f => ?_
  rw [read_imag,read_real]
  change (I * z.val f).im = _
  simp

variable [NormedSpace ℂ G] [IsScalarTower ℝ ℂ G]

theorem action (c : ℂ) (x : G) : c • x = c.re • x + c.im • (I • x) := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ) c.re,
    RCLike.real_smul_eq_coe_smul (K := ℂ) c.im,← mul_smul,← add_smul]
  exact congrArg (· • x) (Complex.re_add_im c).symm

variable [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]

def promote (A : F →L[ℝ] G) (ha : ∀ x, A (I • x) = I • A x) : F →L[ℂ] G :=
  LinearMap.mkContinuous
    { toFun := A
      map_add' := map_add A
      map_smul' := fun c x => by
        change A (c • x) = c • A x
        rw [action,action c (A x),map_add,map_smul,map_smul,ha] }
    ‖A‖ A.le_opNorm

theorem promote_norm (A : F →L[ℝ] G) (ha : ∀ x, A (I • x) = I • A x) :
    ‖promote A ha‖ ≤ ‖A‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) A.le_opNorm


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar
end
