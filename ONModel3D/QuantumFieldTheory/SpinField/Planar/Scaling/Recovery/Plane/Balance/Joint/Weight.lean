module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Price.Bound

/-! An arbitrary positive definite joint weight bounds fidelity by
the geometric mean of the two reciprocal prices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {I : Type*} [Fintype I] [DecidableEq I]
    {P Q J : Matrix I I ℝ}

private theorem sqrt_posDef_of_posDef (hj : J.PosDef) : (CFC.sqrt J).PosDef :=
  (CFC.sqrt_nonneg J).posSemidef.posDef_iff_isUnit.mpr
    ((CFC.isUnit_sqrt_iff J hj.posSemidef.nonneg).mpr hj.isUnit)

private theorem congruence_state (hp : P.PosSemidef) (ht : P.trace = 1) (hj : J.PosDef) :
    let X := CFC.sqrt J * P * CFC.sqrt J
    let a := (P*J).trace
    0 < a ∧ 0 ≤ X ∧ (a⁻¹ • X).trace = 1 := by
  intro X a
  have hx : 0 ≤ X := by
    have he := hp.mul_mul_conjTranspose_same (CFC.sqrt J)
    simpa only [(CFC.sqrt_nonneg J).posSemidef.isHermitian.eq] using he.nonneg
  have hX : X.trace = a := by
    change (CFC.sqrt J * P * CFC.sqrt J).trace = (P*J).trace
    rw [trace_mul_cycle,CFC.sqrt_mul_sqrt_self J hj.posSemidef.nonneg,trace_mul_comm]
  have hz : X ≠ 0 := by
    intro he
    let C := CFC.sqrt J
    have hc : IsUnit C := (sqrt_posDef_of_posDef hj).isUnit
    have he' : C*P*C = 0*C := he.trans (Matrix.zero_mul C).symm
    have hf : C*P = C*0 := (hc.mul_right_cancel he').trans (Matrix.mul_zero C).symm
    have hf' : P = 0 := hc.mul_left_cancel hf
    rw [hf',trace_zero] at ht
    exact zero_ne_one ht
  have ha : 0 < a := hX ▸ lt_of_le_of_ne hx.posSemidef.trace_nonneg
    (fun he => hz (hx.posSemidef.trace_eq_zero_iff.mp he.symm))
  exact ⟨ha,hx,by rw [trace_smul,smul_eq_mul,hX,inv_mul_cancel₀ ha.ne']⟩

theorem fidelity_le_joint (hp : P.PosSemidef) (hq : Q.PosSemidef)
    (ht : P.trace = 1) (hu : Q.trace = 1) (hj : J.PosDef) :
    fidelity P Q ≤ Real.sqrt ((P*J).trace * (Q*J⁻¹).trace) := by
  let C := CFC.sqrt J
  let X := C*P*C
  let Y := C⁻¹*Q*C⁻¹
  let a := (P*J).trace
  let b := (Q*J⁻¹).trace
  have hC : C.PosDef := sqrt_posDef_of_posDef hj
  obtain ⟨ha,hX,hXt⟩ : 0 < a ∧ 0 ≤ X ∧ (a⁻¹ • X).trace = 1 := congruence_state hp ht hj
  obtain ⟨hb,hY,hYt⟩ : 0 < b ∧ 0 ≤ Y ∧ (b⁻¹ • Y).trace = 1 := by
    simpa only [← hj.posSemidef.inv_sqrt] using congruence_state hq hu hj.inv
  have hnorm := fidelity_le_one (hX.posSemidef.smul (inv_nonneg.mpr ha.le)).nonneg
    (hY.posSemidef.smul (inv_nonneg.mpr hb.le)).nonneg hXt hYt
  have he : fidelity X Y = fidelity P Q := fidelity_change hp.nonneg hq.nonneg hC
  rw [fidelity_smul hX hY (inv_nonneg.mpr ha.le) (inv_nonneg.mpr hb.le),he,
    Real.sqrt_inv,Real.sqrt_inv,← _root_.mul_inv_rev,mul_comm (Real.sqrt b) (Real.sqrt a),
    ← Real.sqrt_mul ha.le] at hnorm
  exact (inv_mul_le_one₀ (Real.sqrt_pos.2 (mul_pos ha hb))).mp hnorm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance
end
