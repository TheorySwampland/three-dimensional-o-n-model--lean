module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! The derivative of inversion for a relative perturbation of a
positive matrix, in the Euclidean operator norm. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Optimize

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I]

theorem inverse_deriv {h x : Matrix I I ℝ} (hh : h.PosDef) :
    HasDerivAt (fun t : ℝ => (h+t • (CFC.sqrt h * x * CFC.sqrt h))⁻¹)
      (CFC.sqrt h⁻¹ * (-x) * CFC.sqrt h⁻¹) 0 := by
  let S := CFC.sqrt h
  let v := S*x*S
  let g (t : ℝ) := h+t • v
  have hSq : S*S = h := CFC.sqrt_mul_sqrt_self h hh.posSemidef.nonneg
  have hU : IsUnit (S*S) := hSq.symm ▸ hh.isUnit
  have hS := (Matrix.isUnit_iff_isUnit_det S).mp (isUnit_of_mul_isUnit_left hU)
  have hleft : h⁻¹*S = CFC.sqrt h⁻¹ := by
    conv_lhs => rw [← hSq,Matrix.mul_inv_rev,Matrix.mul_assoc,Matrix.nonsing_inv_mul S hS,Matrix.mul_one]
    exact hh.posSemidef.inv_sqrt
  have hright : S*h⁻¹ = CFC.sqrt h⁻¹ := by
    conv_lhs => rw [← hSq,Matrix.mul_inv_rev,← Matrix.mul_assoc,Matrix.mul_nonsing_inv S hS,Matrix.one_mul]
    exact hh.posSemidef.inv_sqrt
  have hg : HasDerivAt g v 0 := by
    simpa only [g,one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add h
  let u := hh.isUnit.unit
  have hi := hasFDerivAt_ringInverse (𝕜 := ℝ) u
  rw [← Ring.inverse_unit, hh.isUnit.unit_spec] at hi
  have hfd : HasFDerivAt Ring.inverse
      (-(ContinuousLinearMap.mulLeftRight ℝ (Matrix I I ℝ) h⁻¹ h⁻¹)) (g 0) := by
    simpa only [g,zero_smul,add_zero,Matrix.nonsing_inv_eq_ringInverse] using hi
  have hd := hfd.comp_hasDerivAt 0 hg
  have he : -(h⁻¹*v*h⁻¹) = CFC.sqrt h⁻¹ * (-x) * CFC.sqrt h⁻¹ := by
    calc
      _ = -((h⁻¹*S)*x*(S*h⁻¹)) := by simp only [v,Matrix.mul_assoc]
      _ = _ := by rw [hleft,hright,Matrix.mul_neg,Matrix.neg_mul]
  simp only [_root_.neg_apply,ContinuousLinearMap.mulLeftRight_apply,he] at hd
  simpa only [Function.comp_def,g,v,S,Matrix.nonsing_inv_eq_ringInverse] using! hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Optimize
end
