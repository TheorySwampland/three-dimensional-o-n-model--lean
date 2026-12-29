module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Price.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Price.State

/-! Reciprocal normalized tilts retain precisely the fidelity
divided by the geometric mean of the two prices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Optimize

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I] {h : Matrix I I ℝ}
    {P Q : Matrix (G I) (G I) ℝ}

set_option synthInstance.maxSize 512 in
theorem fidelity_tilt (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (ht : P.trace = 1) (hu : Q.trace = 1) (hh : h.PosDef) :
    fidelity (tilt P h) (tilt Q h⁻¹) * Real.sqrt (price P h * price Q h⁻¹) = fidelity P Q := by
  let C := copies (CFC.sqrt h)
  have hcopy := copies_pos hh
  have hC : C.PosDef := by
    change (copies (CFC.sqrt h)).PosDef
    rw [← sqrt_copies hh.posSemidef.nonneg]
    exact (CFC.sqrt_nonneg (copies h)).posSemidef.posDef_iff_isUnit.mpr
      ((CFC.isUnit_sqrt_iff _ hcopy.posSemidef.nonneg).mpr hcopy.isUnit)
  have hCi : copies (CFC.sqrt h⁻¹) = C⁻¹ := by
    rw [← sqrt_copies hh.inv.posSemidef.nonneg,copies_inv,← hcopy.posSemidef.inv_sqrt,
      sqrt_copies hh.posSemidef.nonneg]
  have hp := price_pos hP ht hh
  have hq := price_pos hQ hu hh.inv
  have h1 : 0 ≤ C*P*C := tilt_congruence_nonneg hP
  have h2 : 0 ≤ C⁻¹*Q*C⁻¹ := by
    simpa only [hCi] using tilt_congruence_nonneg (h := h⁻¹) hQ
  simp only [tilt,hCi]
  rw [fidelity_smul h1 h2 (inv_nonneg.mpr hp.le) (inv_nonneg.mpr hq.le),
    fidelity_change hP.nonneg hQ.nonneg hC,Real.sqrt_inv,Real.sqrt_inv,Real.sqrt_mul hp.le,
    ← _root_.mul_inv_rev, mul_comm (Real.sqrt (price Q h⁻¹)) (Real.sqrt (price P h)),
    mul_right_comm,inv_mul_cancel₀ (mul_pos (Real.sqrt_pos.2 hp) (Real.sqrt_pos.2 hq)).ne',one_mul]

set_option synthInstance.maxSize 512 in
theorem fidelity_le_price (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (ht : P.trace = 1) (hu : Q.trace = 1) (hh : h.PosDef) :
    fidelity P Q ^ 2 ≤ price P h * price Q h⁻¹ := by
  have hprice := mul_pos (price_pos hP ht hh) (price_pos hQ hu hh.inv)
  have hle := fidelity_le_one (tilt_nonneg hP hh) (tilt_nonneg hQ hh.inv)
    (tilt_trace hP ht hh) (tilt_trace hQ hu hh.inv)
  have hb : fidelity P Q ≤ Real.sqrt (price P h * price Q h⁻¹) := by
    rw [← fidelity_tilt hP hQ ht hu hh]
    exact mul_le_of_le_one_left (Real.sqrt_nonneg _) hle
  exact ((sq_le_sq₀ (fidelity_nonneg P Q) (Real.sqrt_nonneg _)).mpr hb).trans_eq
    (Real.sq_sqrt hprice.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Optimize
end
