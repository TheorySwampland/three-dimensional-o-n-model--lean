module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Complete

/-! Every real continuous linear map extends canonically by
precomposition on dual tests. Its cost is unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar

open Filter
open scoped Topology

open Complex
open scoped ComplexConjugate

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

def send (A : E →L[ℝ] F) (z : Hull E) := pair (A (real E z)) (A (imag E z))

theorem send_apply (A : E →L[ℝ] F) (z : Hull E) (f : Test F) :
    (send A z).val f = z.val (f.comp A) := by
  rw [send,pair_apply]
  change (((f.comp A) (real E z):ℝ):ℂ) + I*((f.comp A) (imag E z):ℝ) = _
  rw [read_real,read_imag,mul_comm I,re_add_im]

theorem send_bound (A : E →L[ℝ] F) (z : Hull E) : ‖send A z‖ ≤ ‖A‖*‖z‖ := by
  refine (send A z).val.opNorm_le_bound (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun f => ?_
  rw [send_apply]
  refine (z.val.le_opNorm _).trans ?_
  have hh := mul_le_mul_of_nonneg_left (f.opNorm_comp_le A) (norm_nonneg z)
  exact hh.trans_eq (by rw [mul_comm ‖f‖,← mul_assoc,mul_comm ‖z‖])

def extend (A : E →L[ℝ] F) : Hull E →L[ℂ] Hull F :=
  LinearMap.mkContinuous
    { toFun := send A
      map_add' := fun z w => ext fun f => by
        change (send A (z+w)).val f = (send A z).val f + (send A w).val f
        simp only [send_apply]
        rfl
      map_smul' := fun c z => ext fun f => by
        change (send A (c • z)).val f = c * (send A z).val f
        simp only [send_apply]
        rfl }
    ‖A‖ (send_bound A)

theorem extend_apply (A : E →L[ℝ] F) (z : Hull E) (f : Test F) :
    (extend A z).val f = z.val (f.comp A) := send_apply A z f

theorem extend_norm (A : E →L[ℝ] F) : ‖extend A‖ ≤ ‖A‖ :=
  (extend A).opNorm_le_bound (norm_nonneg _) (send_bound A)

theorem extend_real (A : E →L[ℝ] F) (z : Hull E) :
    real F (extend A z) = A (real E z) := re_pair _ _

theorem extend_imag (A : E →L[ℝ] F) (z : Hull E) :
    imag F (extend A z) = A (imag E z) := im_pair _ _

theorem extend_embed (A : E →L[ℝ] F) (x : E) :
    extend A (embed E x) = embed F (A x) := by
  refine ext fun f => ?_
  rw [extend_apply,embed_apply,embed_apply]
  rfl


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar
end
