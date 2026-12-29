module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Wave.Space
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! # Contractions between coordinate blocks

The two coordinate sets may have different cardinalities, and an
empty block is allowed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Recover

open Matrix
open scoped Matrix.Norms.L2Operator

variable {I F J K : Type*} [Fintype I] [Fintype F] [Fintype J] [Fintype K]
    [DecidableEq I] [DecidableEq F] [DecidableEq J] [DecidableEq K]

omit [Fintype I] [Fintype J] [DecidableEq I] in
def pick (e : I → J) : Matrix J I ℂ :=
  (1 : Matrix J J ℂ).submatrix id e

omit [Fintype I] in
theorem pick_gram {e : I → J} (he : Function.Injective e) :
    (pick e)ᴴ * pick e = 1 := by
  ext i j
  simp [pick,Matrix.mul_apply,Matrix.one_apply,he.eq_iff]

theorem norm_pick {e : I → J} (he : Function.Injective e) : ‖pick e‖ ≤ 1 := by
  rw [← sq_le_one_iff₀ (norm_nonneg _),sq,← l2_opNorm_conjTranspose_mul_self,pick_gram he]
  rw [← l2_opNorm_toEuclideanCLM,map_one]
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp

omit [Fintype I] [Fintype F] [DecidableEq I] [DecidableEq F] in
theorem cut_eq (Z : Matrix J K ℂ) (e : I → J) (f : F → K) :
    (pick e)ᴴ * Z * pick f = Z.submatrix e f := by
  ext i j
  simp [pick,Matrix.mul_apply,Matrix.one_apply,ite_mul,mul_ite]

theorem cut_le (Z : Matrix J K ℂ) {e : I → J} {f : F → K}
    (he : Function.Injective e) (hf : Function.Injective f) : ‖Z.submatrix e f‖ ≤ ‖Z‖ := by
  rw [← cut_eq]
  refine (l2_opNorm_mul ..).trans ((mul_le_of_le_one_right (norm_nonneg _) (norm_pick hf)).trans ?_)
  refine (l2_opNorm_mul ..).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
  rw [l2_opNorm_conjTranspose]
  exact norm_pick he

omit [DecidableEq I] [DecidableEq F] in
theorem norm_embed_sq (A : Matrix I F ℂ) :
    ‖Wave.embed A‖ ^ 2 = (Aᴴ*A).trace.re := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ),Wave.inner_embed]
  rfl

omit [DecidableEq I] [DecidableEq F] in
theorem norm_embed_sum (A : Matrix I F ℂ) :
    ‖Wave.embed A‖ ^ 2 = ∑ j, ∑ i, ‖A i j‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type_right]
  rfl

omit [DecidableEq I] [DecidableEq F] in
theorem norm_columns {Z : Matrix I J ℂ} (hz : ‖Z‖ ≤ 1) (A : Matrix J F ℂ) :
    ‖Wave.embed (Z*A)‖ ^ 2 ≤ ‖Wave.embed A‖ ^ 2 := by
  rw [norm_embed_sum,norm_embed_sum]
  apply Finset.sum_le_sum
  intro j _
  let v : EuclideanSpace ℂ J := WithLp.toLp 2 fun i => A i j
  have h := (Z.l2_opNorm_mulVec v).trans (mul_le_of_le_one_left (norm_nonneg _) hz)
  simpa only [EuclideanSpace.norm_sq_eq] using! pow_le_pow_left₀ (norm_nonneg _) h 2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Recover
end
