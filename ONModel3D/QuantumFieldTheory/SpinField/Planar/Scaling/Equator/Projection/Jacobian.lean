module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Window
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Jacobian on the regular part of the Lorentzian inversion

After removing the constant time reflection and scalar multiplier,
the differential is an involution. Its determinant has absolute
value one, without choosing an orthonormal Euclidean basis.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Inversion

open QFTInfra.Foundation
open UniqueCFT.Diamond (minkowski)
open scoped ContDiff

variable {x : Point 2} (past : Bool)

private theorem interval_line (x v : Point 2) :
    HasDerivAt (fun t : ℝ => minkowski (x + t • v) (x + t • v)) (2 * minkowski x v) 0 := by
  have h (i : Fin 3) : HasDerivAt (fun t : ℝ => x i + t * v i) (v i) 0 := by
    simpa only [one_mul] using ((hasDerivAt_id' (0 : ℝ)).mul_const (v i)).const_add (x i)
  apply (((h 0).mul (h 0) |>.sub ((h 1).mul (h 1))).sub ((h 2).mul (h 2))).congr_deriv
  unfold minkowski
  ring

theorem differentiable (hx : minkowski x x ≠ 0) :
    HasFDerivAt (point past) (fderiv ℝ (point past) x) x :=
  ((point_smooth past hx).differentiableAt (by simp)).hasFDerivAt

theorem differential (hx : minkowski x x ≠ 0) (v : Point 2) :
    fderiv ℝ (point past) x v =
      (-minkowski x x)⁻¹ • turn past (v - (2 * minkowski x v / minkowski x x) • x) := by
  have hl : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have hd : HasFDerivAt (point past) (fderiv ℝ (point past) x) (x + (0 : ℝ) • v) := by
    simpa using differentiable past hx
  have hv := (turn past).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl
  have hi := (interval_line x v).neg.inv (by simpa using hx)
  apply (hd.comp_hasDerivAt (0 : ℝ) hl).unique
  apply (hi.smul hv).congr_deriv
  simp only [Pi.neg_apply, Pi.inv_apply, Function.comp_apply, zero_smul, add_zero, neg_neg, neg_sq,
    ContinuousLinearEquiv.coe_coe, map_sub, map_smul, smul_sub, smul_smul]
  rw [sub_eq_add_neg, ← neg_smul]
  congr 2
  ring

private def frame (past : Bool) (x : Point 2) : Point 2 →L[ℝ] Point 2 :=
  (-minkowski x x) • (turn past).toContinuousLinearMap.comp (fderiv ℝ (point past) x)

private theorem frame_apply (hx : minkowski x x ≠ 0) (v : Point 2) :
    frame past x v = v - (2 * minkowski x v / minkowski x x) • x := by
  change (-minkowski x x) • turn past (fderiv ℝ (point past) x v) = _
  rw [differential past hx, map_smul, turn_twice, smul_inv_smul₀ (neg_ne_zero.mpr hx)]

private theorem frame_twice (hx : minkowski x x ≠ 0) (v : Point 2) :
    frame past x (frame past x v) = v := by
  have h (a : ℝ) : minkowski x (v - a • x) = minkowski x v - a * minkowski x x := by
    simp only [minkowski, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have he : minkowski x (frame past x v) = -minkowski x v := by
    rw [frame_apply past hx, h, div_mul_cancel₀ _ hx]
    ring
  rw [frame_apply past hx, he, frame_apply past hx, mul_neg, neg_div, neg_smul,
    sub_neg_eq_add, sub_add_cancel]

private theorem unit_det (T : Point 2 →L[ℝ] Point 2) (h : ∀ v, T (T v) = v) : |T.det| = 1 := by
  have hi : T.toLinearMap.comp T.toLinearMap = LinearMap.id := LinearMap.ext h
  have he : T.det ^ 2 = 1 := by
    rw [sq]
    exact (LinearMap.det_comp T.toLinearMap T.toLinearMap).symm.trans
      ((congrArg LinearMap.det hi).trans LinearMap.det_id)
  rcases sq_eq_one_iff.mp he with h₁ | h₁ <;> simp [h₁]

theorem jacobian (hx : minkowski x x ≠ 0) :
    |(fderiv ℝ (point past) x).det| = |minkowski x x|⁻¹ ^ 3 := by
  have hh := unit_det _ (frame_twice past hx)
  let T := (turn past).toContinuousLinearMap
  let A := (fderiv ℝ (point past) x).toLinearMap
  have ht : |LinearMap.det T.toLinearMap| = 1 := unit_det T (turn_twice past)
  change |LinearMap.det ((-minkowski x x) • T.toLinearMap.comp A)| = 1 at hh
  rw [LinearMap.det_smul, LinearMap.det_comp, abs_mul, abs_mul, ht, one_mul, abs_pow, abs_neg,
    show Module.finrank ℝ (Point 2) = 3 by simp [Point]] at hh
  rw [inv_pow, ← one_div, eq_div_iff (pow_ne_zero 3 (abs_pos.mpr hx).ne'), mul_comm]
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Inversion
end
