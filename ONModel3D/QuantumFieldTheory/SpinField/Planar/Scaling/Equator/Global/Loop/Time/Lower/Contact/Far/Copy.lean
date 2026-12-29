module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Wave.Norm

/-! Independent coordinate actions and the isometric inclusion into two copies. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Far

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker

variable {I : Type*} [Fintype I] [DecidableEq I]

def first (X : EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I) :
    EuclideanSpace ℂ (I × I) →L[ℂ] EuclideanSpace ℂ (I × I) :=
  Light.Wave.rows I ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := I)).symm X)

def second (X : EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I) :
    EuclideanSpace ℂ (I × I) →L[ℂ] EuclideanSpace ℂ (I × I) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (n := I × I)
    ((1 : Matrix I I ℂ) ⊗ₖ (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := I)).symm X)

variable (X Y : EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I)

theorem first_add : first (X + Y) = first X + first Y := by
  simp only [first,Light.Wave.rows,map_add,add_kronecker]

theorem first_mul : first (X * Y) = first X * first Y := by
  unfold first Light.Wave.rows
  rw [map_mul (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := I)).symm,
    ← map_mul (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := I × I)),
    ← mul_kronecker_mul,Matrix.one_mul]

theorem first_le : ‖first X‖ ≤ ‖X‖ := by
  rw [first,Light.Wave.rows,l2_opNorm_toEuclideanCLM]
  refine (Light.Wave.norm_right _).trans_eq ?_
  rw [← l2_opNorm_toEuclideanCLM,StarAlgEquiv.apply_symm_apply]

theorem commute_second : Commute (first X) (second Y) := by
  simp only [Commute,SemiconjBy,first,second,Light.Wave.rows,← map_mul,
    ← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]

theorem first_apply (v : EuclideanSpace ℂ (I × I)) (a b : I) :
    first X v (a,b) = ∑ c, (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := I)).symm X a c * v (c,b) := by
  unfold first Light.Wave.rows
  simp [ofLp_toEuclideanCLM,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,
    kroneckerMap_apply,Matrix.one_apply,ite_mul,mul_ite]

theorem second_apply (v : EuclideanSpace ℂ (I × I)) (a b : I) :
    second X v (a,b) = ∑ c, (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := I)).symm X b c * v (a,c) := by
  unfold second
  simp [ofLp_toEuclideanCLM,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,
    kroneckerMap_apply,Matrix.one_apply,ite_mul]

/-- Include one copy by placing the prescribed unit vector in the second slot. -/
def copy (x : EuclideanSpace ℂ I) (hx : ‖x‖ = 1) :
    EuclideanSpace ℂ I →ₗᵢ[ℂ] EuclideanSpace ℂ (I × I) where
  toFun y := WithLp.toLp 2 fun p => y p.1 * x p.2
  map_add' y z := by
    ext ⟨a,b⟩
    exact add_mul (y a) (z a) (x b)
  map_smul' c y := by
    ext ⟨a,b⟩
    exact mul_assoc c (y a) (x b)
  norm_map' y := by
    change ‖(WithLp.toLp 2 (fun p : I × I => y p.1 * x p.2) : EuclideanSpace ℂ (I × I))‖ = ‖y‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    simp only [Fintype.sum_prod_type,norm_mul,mul_pow,← Finset.mul_sum,
      ← EuclideanSpace.norm_sq_eq x,hx,one_pow,mul_one]

omit [DecidableEq I] in
@[simp] theorem copy_apply (x : EuclideanSpace ℂ I) (hx : ‖x‖ = 1)
    (y : EuclideanSpace ℂ I) (p : I × I) : copy x hx y p = y p.1 * x p.2 := rfl

theorem first_copy (x : EuclideanSpace ℂ I) (hx : ‖x‖ = 1)
    (X : EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I) (y : EuclideanSpace ℂ I) :
    first X (copy x hx y) = copy x hx (X y) := by
  ext ⟨a,b⟩
  have ha : (X y) a = ∑ c, (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := I)).symm X a c * y c := by
    conv_lhs => rw [← StarAlgEquiv.apply_symm_apply (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := I)) X]
    rfl
  simp only [first_apply,copy_apply,← mul_assoc,← Finset.sum_mul,ha]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Far
end
