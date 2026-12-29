module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Convex
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Variational
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Weight
import ONModel3D.StatisticalMechanics.FixedCenter.Five.Matrix.Tangent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The reciprocal trace price bounds fidelity without normalization.
Minimizing the price gives monotonicity in the positive matrix order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint

open Matrix
open QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Linear (trace_mul_nonneg)
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {I : Type*} [Fintype I] [DecidableEq I] {P Q R S H : Matrix I I ℝ}

theorem fidelity_le_value (hp : 0 ≤ P) (hq : 0 ≤ Q) (hh : H.PosDef) :
    fidelity P Q ≤ value P Q H := by
  let x := (P*H).trace
  let y := (Q*H⁻¹).trace
  have hx : 0 ≤ x := trace_mul_nonneg hp.posSemidef hh.posSemidef
  have hy : 0 ≤ y := trace_mul_nonneg hq.posSemidef hh.inv.posSemidef
  have hmean : Real.sqrt (x*y) ≤ value P Q H := by
    change Real.sqrt (x*y) ≤ (x+y)/2
    rw [Real.sqrt_mul hx]
    nlinarith only [sq_nonneg (Real.sqrt x - Real.sqrt y),Real.sq_sqrt hx,Real.sq_sqrt hy]
  by_cases hP0 : P = 0
  · have hzero : fidelity P Q = 0 := by simp [hP0,fidelity,nuclear]
    rw [hzero]
    exact (Real.sqrt_nonneg _).trans hmean
  by_cases hQ0 : Q = 0
  · have hzero : fidelity P Q = 0 := by simp [hQ0,fidelity,nuclear]
    rw [hzero]
    exact (Real.sqrt_nonneg _).trans hmean
  have hp' : 0 < P.trace := lt_of_le_of_ne hp.posSemidef.trace_nonneg
    (fun h => hP0 (hp.posSemidef.trace_eq_zero_iff.mp h.symm))
  have hq' : 0 < Q.trace := lt_of_le_of_ne hq.posSemidef.trace_nonneg
    (fun h => hQ0 (hq.posSemidef.trace_eq_zero_iff.mp h.symm))
  let p := (P.trace)⁻¹
  let q := (Q.trace)⁻¹
  have hp0 : 0 < p := inv_pos.mpr hp'
  have hq0 : 0 < q := inv_pos.mpr hq'
  have htP : (p • P).trace = 1 := by rw [trace_smul,smul_eq_mul,inv_mul_cancel₀ hp'.ne']
  have htQ : (q • Q).trace = 1 := by rw [trace_smul,smul_eq_mul,inv_mul_cancel₀ hq'.ne']
  have he := fidelity_le_joint (hp.posSemidef.smul hp0.le) (hq.posSemidef.smul hq0.le) htP htQ hh
  rw [fidelity_smul hp hq hp0.le hq0.le,Matrix.smul_mul,Matrix.smul_mul,
    trace_smul,trace_smul,smul_eq_mul,smul_eq_mul] at he
  have hmul : (p*x)*(q*y) = (p*q)*(x*y) := by ring
  change Real.sqrt p * Real.sqrt q * fidelity P Q ≤ Real.sqrt ((p*x)*(q*y)) at he
  rw [hmul,Real.sqrt_mul (mul_nonneg hp0.le hq0.le),Real.sqrt_mul hp0.le] at he
  exact (le_of_mul_le_mul_left he (mul_pos (Real.sqrt_pos.2 hp0) (Real.sqrt_pos.2 hq0))).trans hmean

theorem value_mono (hpr : P ≤ R) (hqs : Q ≤ S) (hh : H.PosDef) :
    value P Q H ≤ value R S H := by
  have hp' := trace_mul_nonneg (Matrix.le_iff.mp hpr) hh.posSemidef
  have hq' := trace_mul_nonneg (Matrix.le_iff.mp hqs) hh.inv.posSemidef
  rw [Matrix.sub_mul,trace_sub] at hp' hq'
  unfold value
  linarith only [hp',hq']

theorem fidelity_mono (hp : 0 ≤ P) (hpr : P ≤ R) (hq : 0 ≤ Q) (hqs : Q ≤ S) :
    fidelity P Q ≤ fidelity R S := by
  by_contra! h
  obtain ⟨H,hH,hlt⟩ := variational (hp.trans hpr) (hq.trans hqs) h
  exact (not_lt_of_ge ((fidelity_le_value hp hq hH).trans (value_mono hpr hqs hH))) hlt

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint
end
