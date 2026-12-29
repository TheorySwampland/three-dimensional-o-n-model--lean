module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Optimize.Price

/-! The common tensor weight normalizes each tilted state by
the trace of the unnormalized positive congruence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Optimize

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator Kronecker

variable {I : Type} [Fintype I] [DecidableEq I] {h : Matrix I I ℝ}
    {P : Matrix (G I) (G I) ℝ}

omit [Fintype I] [DecidableEq I] in
theorem copies_pos (hh : h.PosDef) : (copies h).PosDef := by
  have h₁ : (twice h).PosDef := hh.kronecker hh
  have h₂ : (twice (twice h)).PosDef := h₁.kronecker h₁
  have h₃ : (twice (twice (twice h))).PosDef := h₂.kronecker h₂
  exact h₃.kronecker h₃

set_option synthInstance.maxSize 512 in
theorem copies_inv (h : Matrix I I ℝ) : copies h⁻¹ = (copies h)⁻¹ := by
  simp only [copies,twice,inv_kronecker]

theorem tilt_congruence_nonneg (hp : P.PosSemidef) :
    0 ≤ copies (CFC.sqrt h) * P * copies (CFC.sqrt h) := by
  let C := copies (CFC.sqrt h)
  have hc : C.PosSemidef := (copies_nonneg (CFC.sqrt_nonneg h)).posSemidef
  exact (show (C*P*C).PosSemidef from
    by simpa only [hc.isHermitian.eq] using hp.mul_mul_conjTranspose_same C).nonneg

set_option synthInstance.maxSize 512 in
theorem trace_congruence_price (P : Matrix (G I) (G I) ℝ) (hh : 0 ≤ h) :
    (copies (CFC.sqrt h) * P * copies (CFC.sqrt h)).trace = price P h := by
  rw [← sqrt_copies hh,trace_mul_cycle,CFC.sqrt_mul_sqrt_self (copies h) (copies_nonneg hh),
    trace_mul_comm,price]

theorem tilt_nonneg (hp : P.PosSemidef) (hh : h.PosDef) : 0 ≤ tilt P h := by
  have hC := tilt_congruence_nonneg (h := h) hp
  have hp' := hC.posSemidef.trace_nonneg
  rw [trace_congruence_price P hh.posSemidef.nonneg] at hp'
  exact (hC.posSemidef.smul (inv_nonneg.mpr hp')).nonneg

theorem tilt_trace (hp : P.PosSemidef) (ht : P.trace = 1) (hh : h.PosDef) :
    (tilt P h).trace = 1 := by
  rw [tilt,trace_smul,smul_eq_mul,trace_congruence_price P hh.posSemidef.nonneg,
    inv_mul_cancel₀ (price_pos hp ht hh).ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Optimize
end
