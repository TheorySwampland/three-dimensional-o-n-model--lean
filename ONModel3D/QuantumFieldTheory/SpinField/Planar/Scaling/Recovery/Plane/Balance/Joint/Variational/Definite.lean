module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Fidelity
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Absolute
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Weight

/-! For positive definite states the reciprocal trace minimum is
realized by the positive solution of the matrix congruence equation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {I : Type*} [Fintype I] [DecidableEq I] {P Q : Matrix I I ℝ}

private theorem fidelity_trace_sqrt (hq : 0 ≤ Q) :
    fidelity P Q = (CFC.sqrt (CFC.sqrt P * Q * CFC.sqrt P)).trace := by
  unfold fidelity
  rw [← nuclear_transpose (CFC.sqrt P * CFC.sqrt Q),transpose_mul,sqrt_symmetric,
    sqrt_symmetric,nuclear,transpose_mul,sqrt_symmetric,sqrt_symmetric]
  have he : (CFC.sqrt P * CFC.sqrt Q) * (CFC.sqrt Q * CFC.sqrt P) =
      CFC.sqrt P * Q * CFC.sqrt P := calc
    _ = CFC.sqrt P * (CFC.sqrt Q * CFC.sqrt Q) * CFC.sqrt P := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [CFC.sqrt_mul_sqrt_self Q hq]
  rw [he]

theorem variational_definite (hp : P.PosDef) (hq : Q.PosDef) :
    ∃ H : Matrix I I ℝ, H.PosDef ∧
      (P*H).trace = fidelity P Q ∧ (Q*H⁻¹).trace = fidelity P Q := by
  let S := CFC.sqrt P
  let R := S⁻¹
  let W := CFC.sqrt (S*Q*S)
  let H := R*W*R
  have hS : S.PosDef := sqrt_posDef_of_posDef hp
  have hR : R.PosDef := hS.inv
  have hS' : Sᴴ = S := hS.isHermitian.eq
  have hR' : Rᴴ = R := hR.isHermitian.eq
  have hSQ : (S*Q*S).PosDef := by
    simpa only [hS'] using hq.conjTranspose_mul_mul_same hS.mulVec_injective
  have hW : W.PosDef := sqrt_posDef_of_posDef hSQ
  have hH : H.PosDef := by
    simpa only [hR'] using hW.conjTranspose_mul_mul_same hR.mulVec_injective
  have hdet : IsUnit S.det := S.isUnit_iff_isUnit_det.mp hS.isUnit
  have hRS : R*S = 1 := Matrix.nonsing_inv_mul S hdet
  have hSR : S*R = 1 := Matrix.mul_nonsing_inv S hdet
  have hSS : S*S = P := CFC.sqrt_mul_sqrt_self P hp.posSemidef.nonneg
  have hWW : W*W = S*Q*S := CFC.sqrt_mul_sqrt_self _ hSQ.posSemidef.nonneg
  have hRPR : R*P*R = 1 := calc
    _ = (R*S)*(S*R) := by rw [← hSS]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hRS,hSR,Matrix.one_mul]
  have hHPH : H*P*H = Q := calc
    _ = R*W*(R*P*R)*W*R := by simp only [H,Matrix.mul_assoc]
    _ = R*(W*W)*R := by rw [hRPR,Matrix.mul_one,Matrix.mul_assoc R W W]
    _ = (R*S)*Q*(S*R) := by rw [hWW]; simp only [Matrix.mul_assoc]
    _ = Q := by rw [hRS,hSR,Matrix.one_mul,Matrix.mul_one]
  have ht : (P*H).trace = fidelity P Q := calc
    _ = (R*P*R*W).trace := by
      change (P*(R*W*R)).trace = _
      rw [← Matrix.mul_assoc P (R*W) R,← Matrix.mul_assoc P R W,
        trace_mul_cycle (P*R) W R,← Matrix.mul_assoc R P R]
    _ = W.trace := by rw [hRPR,Matrix.one_mul]
    _ = _ := (fidelity_trace_sqrt hq.posSemidef.nonneg).symm
  refine ⟨H,hH,ht,?_⟩
  have he : Q*H⁻¹ = H*P := by
    rw [← hHPH,Matrix.mul_nonsing_inv_cancel_right _ _ (H.isUnit_iff_isUnit_det.mp hH.isUnit)]
  rw [he,trace_mul_comm,ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint
end
