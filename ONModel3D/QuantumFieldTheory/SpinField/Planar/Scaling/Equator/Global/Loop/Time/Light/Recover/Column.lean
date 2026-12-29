module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Recover.Cut

/-! # The full exterior action in matrix coordinates -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Recover

open Matrix
open scoped Matrix.Norms.L2Operator

variable {I K : Type*}

def asMatrix (x : Wave.Space I K) : Matrix I K ℂ :=
  Matrix.of fun i k => x (i,k)

@[simp] theorem asMatrix_embed (A : Matrix I K ℂ) : asMatrix (Wave.embed A) = A := rfl

@[simp] theorem embed_asMatrix (x : Wave.Space I K) : Wave.embed (asMatrix x) = x := rfl

variable [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]

omit [DecidableEq I] [DecidableEq K] in
theorem norm_adjoint (A : Matrix I K ℂ) : ‖Wave.embed Aᴴ‖ = ‖Wave.embed A‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),norm_embed_sq,norm_embed_sq,
    conjTranspose_conjTranspose,Matrix.trace_mul_comm]

def columns (I : Type*) [Fintype I] (Z : Matrix K K ℂ) :
    Wave.Space I K →L[ℂ] Wave.Space I K :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => Wave.embed (asMatrix x * Z)
      map_add' := fun x y => by
        rw [show asMatrix (x+y) = asMatrix x + asMatrix y from rfl,Matrix.add_mul]
        rfl
      map_smul' := fun c x => by
        rw [show asMatrix (c • x) = c • asMatrix x from rfl,Matrix.smul_mul]
        rfl }

omit [DecidableEq I] [DecidableEq K] in
theorem columns_embed (Z : Matrix K K ℂ) (A : Matrix I K ℂ) :
    columns I Z (Wave.embed A) = Wave.embed (A * Z) := rfl

omit [DecidableEq I] in
theorem columns_bound {Z : Matrix K K ℂ} (hz : ‖Z‖ ≤ 1) : ‖columns I Z‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul,← embed_asMatrix x,columns_embed,← norm_adjoint,conjTranspose_mul,
    ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  refine (norm_columns ((l2_opNorm_conjTranspose _).trans_le hz) (asMatrix x)ᴴ).trans ?_
  rw [norm_adjoint]

theorem columns_commute (Z : Matrix K K ℂ) (X : Matrix I I ℂ) :
    Commute (columns I Z) (Wave.rows K X) := by
  apply ContinuousLinearMap.ext
  intro x
  change columns I Z (Wave.rows K X x) = Wave.rows K X (columns I Z x)
  rw [← embed_asMatrix x,Wave.rows_embed,columns_embed,columns_embed,Wave.rows_embed,
    Matrix.mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Recover
end
