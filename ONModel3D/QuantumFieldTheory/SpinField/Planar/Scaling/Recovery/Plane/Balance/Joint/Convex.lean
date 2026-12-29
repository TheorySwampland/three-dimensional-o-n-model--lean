module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Convex.Inverse
import Mathlib.Tactic.Linarith

/-! The joint reciprocal-price function is continuous and convex on
the cone of real positive definite matrices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {I : Type*} [Fintype I] [DecidableEq I]

def value (P Q h : Matrix I I ℝ) : ℝ :=
  ((P*h).trace + (Q*h⁻¹).trace)/2

theorem convex_value (P : Matrix I I ℝ) {Q : Matrix I I ℝ} (hq : 0 ≤ Q) :
    ConvexOn ℝ {h | h.PosDef} (value P Q) := by
  refine ⟨posDef_convex,?_⟩
  intro X hx Y hy a b ha hb hab
  let Z := a • X + b • Y
  let S := CFC.sqrt Q
  have hi : (a • X⁻¹ + b • Y⁻¹ - Z⁻¹).PosSemidef :=
    Matrix.le_iff.mp (convex_inverse.2 hx hy ha hb hab)
  have hs : Sᴴ = S := (CFC.sqrt_nonneg Q).posSemidef.isHermitian.eq
  have hsq : S*S = Q := CFC.sqrt_mul_sqrt_self Q hq
  have ht := (hi.conjTranspose_mul_mul_same S).trace_nonneg
  rw [hs,trace_mul_cycle,hsq,mul_sub,mul_add,Matrix.mul_smul,Matrix.mul_smul,
    trace_sub,trace_add,trace_smul,trace_smul,smul_eq_mul,smul_eq_mul] at ht
  change value P Q Z ≤ a • value P Q X + b • value P Q Y
  simp only [value,Z,mul_add,Matrix.mul_smul,trace_add,trace_smul,smul_eq_mul]
  linarith only [ht]

theorem continuous_value (P Q : Matrix I I ℝ) : ContinuousOn (value P Q) {h | h.PosDef} := by
  have hi : ContinuousOn (fun h : Matrix I I ℝ => h⁻¹) {h | h.PosDef} := by
    intro h hh
    have hu := (show h.PosDef from hh).isUnit
    have hc := NormedRing.inverse_continuousAt hu.unit
    rw [hu.unit_spec] at hc
    simpa only [Matrix.nonsing_inv_eq_ringInverse] using hc.continuousWithinAt
  have ht : Continuous (Matrix.trace : Matrix I I ℝ → ℝ) := continuous_id.matrix_trace
  have hp : Continuous (fun h : Matrix I I ℝ => (P*h).trace) :=
    ht.comp (continuous_const.mul continuous_id)
  have hq : ContinuousOn (fun h : Matrix I I ℝ => (Q*h⁻¹).trace) {h | h.PosDef} :=
    ht.comp_continuousOn (continuous_const.continuousOn.mul hi)
  exact (hp.continuousOn.add hq).div_const 2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint
end
