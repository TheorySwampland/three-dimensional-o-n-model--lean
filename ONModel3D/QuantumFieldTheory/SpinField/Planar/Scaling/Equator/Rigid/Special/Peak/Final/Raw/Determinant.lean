module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Jacobian
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The absolute determinant of the moving center accounts for the radial
variation of the conformal scale in addition to the cubic dilation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Motion

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Sphere
open scoped Topology

variable {t s u : ℝ} {x y q z : Point 2}

private theorem radial_det {L : Point 2 →L[ℝ] Point 2} {a b : ℝ}
    (h : ∀ v, L v = a • v + (b * (x ⬝ᵥ v)) • x) :
    L.det = a^2 * (a + b * (x ⬝ᵥ x)) := by
  have he (i j : Fin 3) : LinearMap.toMatrix' L.toLinearMap i j =
      a * (if i = j then 1 else 0) + b*x j*x i := by
    change L (Pi.single j 1) i = _
    rw [h,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
      dotProduct_single,mul_one,Pi.single_apply]
  rw [ContinuousLinearMap.det,← LinearMap.det_toMatrix',Matrix.det_fin_three]
  simp [he,dotProduct,Fin.sum_univ_three]
  ring

theorem det_moving (t : ℝ) (hs : 0 ≤ s) (hu : u ∈ Icc (0:ℝ) 1) (x : Point 2) :
    (fderiv ℝ (fun y => moving t s y u) x).det = -jacobian t s x u := by
  have hd := D_pos hs x
  have hq := Q_nonneg hs x
  have hp : 0 < 1 + u*Q s x := add_pos_of_pos_of_nonneg one_pos (mul_nonneg hu.1 hq)
  rw [radial_det (moving_tangent t hs hu.1 x),self_dot,jacobian,stretch,J]
  field_simp
  rw [D,Q]
  ring

theorem abs_det_moving (t : ℝ) (hs : 0 ≤ s) (hu : u ∈ Icc (0:ℝ) 1) (x : Point 2) :
    |(fderiv ℝ (fun y => moving t s y u) x).det| = jacobian t s x u := by
  rw [det_moving t hs hu,abs_neg,abs_of_pos (jacobian_pos t hs x hu)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Motion
end
