module

public import Mathlib.Analysis.Matrix.Order
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Kronecker

/-! Normalizing a reflected square root by a positive product cap gives a contraction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator Kronecker

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem cap_contract_right {P : Matrix (I × I) (I × I) ℝ} {a : Matrix I I ℝ}
    (hp : 0 ≤ P) (ha : a.PosDef) (hb : P ≤ a ⊗ₖ a) :
    ‖CFC.sqrt P * ((CFC.sqrt a)⁻¹ ⊗ₖ (CFC.sqrt a)⁻¹)‖ ≤ 1 := by
  let s := CFC.sqrt a
  let R := s⁻¹ ⊗ₖ s⁻¹
  let Q := CFC.sqrt P
  have hS : s.PosSemidef := (CFC.sqrt_nonneg a).posSemidef
  have hD : IsUnit s.det := (Matrix.isUnit_iff_isUnit_det s).mp
    ((CFC.isUnit_sqrt_iff a ha.posSemidef.nonneg).mpr ha.isUnit)
  have hSS : s * s = a := CFC.sqrt_mul_sqrt_self a ha.posSemidef.nonneg
  have hInv : s⁻¹ * a * s⁻¹ = 1 := by
    calc
      _ = (s⁻¹ * s) * (s * s⁻¹) := by rw [← hSS]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [nonsing_inv_mul _ hD,mul_nonsing_inv _ hD,Matrix.one_mul]
  have hR : Rᴴ = R := by
    change (s⁻¹ ⊗ₖ s⁻¹)ᴴ = s⁻¹ ⊗ₖ s⁻¹
    rw [conjTranspose_kronecker,hS.inv.isHermitian.eq]
  have hQ : Qᴴ = Q := (CFC.sqrt_nonneg P).posSemidef.isHermitian.eq
  have hQQ : Q * Q = P := CFC.sqrt_mul_sqrt_self P hp
  have hcap : Rᴴ * P * R ≤ Rᴴ * (a ⊗ₖ a) * R := by
    rw [Matrix.le_iff,← Matrix.sub_mul,← Matrix.mul_sub]
    exact (Matrix.le_iff.mp hb).conjTranspose_mul_mul_same R
  have hcap' : Rᴴ * (a ⊗ₖ a) * R = 1 := by
    rw [hR]
    change (s⁻¹ ⊗ₖ s⁻¹) * (a ⊗ₖ a) * (s⁻¹ ⊗ₖ s⁻¹) = 1
    rw [← mul_kronecker_mul,← mul_kronecker_mul,hInv,one_kronecker_one]
  apply (gram_le_one_iff (Q * R)).mp
  calc
    (Q * R)ᴴ * (Q * R) = Rᴴ * (Q * Q) * R := by
      rw [conjTranspose_mul,hQ]
      simp only [Matrix.mul_assoc]
    _ = Rᴴ * P * R := by rw [hQQ]
    _ ≤ 1 := hcap.trans_eq hcap'

theorem cap_contract {P : Matrix (I × I) (I × I) ℝ} {a : Matrix I I ℝ}
    (hp : 0 ≤ P) (ha : a.PosDef) (hb : P ≤ a ⊗ₖ a) :
    ‖((CFC.sqrt a)⁻¹ ⊗ₖ (CFC.sqrt a)⁻¹) * CFC.sqrt P‖ ≤ 1 := by
  rw [← l2_opNorm_conjTranspose]
  simpa only [conjTranspose_mul,conjTranspose_kronecker,
    (CFC.sqrt_nonneg a).posSemidef.inv.isHermitian.eq,
    (CFC.sqrt_nonneg P).posSemidef.isHermitian.eq] using cap_contract_right hp ha hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance
end
