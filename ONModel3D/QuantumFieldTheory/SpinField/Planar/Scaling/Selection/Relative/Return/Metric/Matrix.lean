module

public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Tactic.NoncommRing

/-! Change a period increment and its Gram form by the same
invertible coordinate matrix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Metric

open scoped Matrix

variable {ι R S : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [CommRing S]

def feedback (A : (Matrix ι ι R)ˣ) (U : Matrix ι ι R) : Matrix ι ι R :=
  (A : Matrix ι ι R) * U * (↑A⁻¹ : Matrix ι ι R)

def gram (A : (Matrix ι ι R)ˣ) (H : Matrix ι ι R) : Matrix ι ι R :=
  (↑A⁻¹ : Matrix ι ι R)ᵀ * H * (↑A⁻¹ : Matrix ι ι R)

theorem gram_swap (A : (Matrix ι ι R)ˣ) {H : Matrix ι ι R} (hH : Hᵀ = H) :
    (gram A H)ᵀ = gram A H := by
  simp only [gram,Matrix.transpose_mul,Matrix.transpose_transpose,hH,mul_assoc]

theorem reciprocity (A : (Matrix ι ι R)ˣ) {H U : Matrix ι ι R}
    (h : H * U = Uᵀ * H) :
    gram A H * feedback A U = (feedback A U)ᵀ * gram A H := by
  let C : Matrix ι ι R := A
  let B : Matrix ι ι R := ↑A⁻¹
  have hB : B*C = 1 := A.inv_mul
  have hBt : Cᵀ*Bᵀ = 1 := by rw [← Matrix.transpose_mul,hB,Matrix.transpose_one]
  calc
    _ = Bᵀ*H*(B*C)*U*B := by
      change (Bᵀ*H*B)*(C*U*B) = _
      noncomm_ring
    _ = Bᵀ*(H*U)*B := by rw [hB,mul_one,mul_assoc (Bᵀ) H U]
    _ = Bᵀ*(Uᵀ*H)*B := by rw [h]
    _ = Bᵀ*Uᵀ*(Cᵀ*Bᵀ)*H*B := by rw [hBt,mul_one,mul_assoc (Bᵀ) Uᵀ H]
    _ = _ := by
      change Bᵀ*Uᵀ*(Cᵀ*Bᵀ)*H*B = (C*U*B)ᵀ*(Bᵀ*H*B)
      simp only [Matrix.transpose_mul,mul_assoc]

theorem shift_reciprocity {H U : Matrix ι ι R} (h : H*U = Uᵀ*H) :
    H*(U-1) = (U-1)ᵀ*H := by
  simp only [Matrix.transpose_sub,Matrix.transpose_one,mul_sub,sub_mul,mul_one,one_mul,h]

theorem feedback_shift (A : (Matrix ι ι R)ˣ) (U : Matrix ι ι R) :
    feedback A (U-1) = feedback A U-1 := by
  simp only [feedback,mul_sub,sub_mul,mul_one,A.mul_inv]

theorem map_gram (φ : R →+* S) (A : (Matrix ι ι R)ˣ) (H : Matrix ι ι R) :
    (gram A H).map φ = ((↑A⁻¹ : Matrix ι ι R).map φ)ᵀ * H.map φ *
      (↑A⁻¹ : Matrix ι ι R).map φ := by
  simp only [gram,Matrix.map_mul,Matrix.transpose_map]

theorem map_inverse_one (φ : R →+* S) (A : (Matrix ι ι R)ˣ)
    (hA : (A : Matrix ι ι R).map φ = 1) :
    (↑A⁻¹ : Matrix ι ι R).map φ = 1 := by
  have hm := congrArg φ.mapMatrix A.inv_mul
  rw [map_mul,map_one] at hm
  change (↑A⁻¹ : Matrix ι ι R).map φ * (A : Matrix ι ι R).map φ = 1 at hm
  simpa only [hA,mul_one] using hm

theorem map_gram_of_unit (φ : R →+* S) (A : (Matrix ι ι R)ˣ) (H : Matrix ι ι R)
    (hA : (A : Matrix ι ι R).map φ = 1) :
    (gram A H).map φ = H.map φ := by
  rw [map_gram,map_inverse_one φ A hA,Matrix.transpose_one,one_mul,mul_one]

theorem map_gram_positive (φ : R →+* ℝ) (A : (Matrix ι ι R)ˣ) {H : Matrix ι ι R}
    (hH : (H.map φ).PosDef) : ((gram A H).map φ).PosDef := by
  have hUnit : IsUnit ((↑A⁻¹ : Matrix ι ι R).map φ) :=
    (Units.isUnit A⁻¹).map φ.mapMatrix
  rw [map_gram,← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hH.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hUnit)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Metric
end
