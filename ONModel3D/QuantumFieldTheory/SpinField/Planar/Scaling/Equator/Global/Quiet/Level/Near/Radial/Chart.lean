module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Shape
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Radial stereographic coordinates and their derivatives.
Write z for the signed axial coordinate, u for the transverse
radius, w for the inverse conformal denominator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Radial

open Real Set Filter
open QFTInfra.Foundation (Point)
open Critical.Interaction (radius)
open scoped Topology ContDiff

def den (r : ℝ) := 1 + r^2/4
def w (r : ℝ) := (den r)⁻¹
def z (r : ℝ) := 2*w r - 1
def u (r : ℝ) := r*w r
def factor (d r : ℝ) := den r ^ (-d)

variable {d r : ℝ}

theorem den_one (r : ℝ) : 1 ≤ den r := le_add_of_nonneg_right (by positivity)

theorem den_pos (r : ℝ) : 0 < den r := zero_lt_one.trans_le (den_one r)

theorem w_pos (r : ℝ) : 0 < w r := inv_pos.mpr (den_pos r)

theorem w_le (r : ℝ) : w r ≤ 1 := inv_le_one_of_one_le₀ (den_one r)

theorem factor_pos (d r : ℝ) : 0 < factor d r := rpow_pos_of_pos (den_pos r) _

theorem factor_eq (d r : ℝ) : factor d r = w r ^ d := by
  rw [factor,w,rpow_neg (den_pos _).le,inv_rpow (den_pos _).le]

theorem z_abs (r : ℝ) : |z r| ≤ 1 := by
  rw [z,abs_le]
  constructor <;> linarith only [w_pos r,w_le r]

theorem u_pos (hr : 0 < r) : 0 < u r := mul_pos hr (w_pos r)

theorem circle (r : ℝ) : z r ^ 2 + u r ^ 2 = 1 := by
  rw [z,u,w,den]
  field_simp
  ring

theorem u_abs (r : ℝ) : |u r| ≤ 1 :=
  (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp (by
    rw [sq_abs,one_pow]
    linarith only [circle r,sq_nonneg (z r)])

theorem z_axis (x : Point 2) : z (radius x) = axis x := by
  rw [z,w,den,axis,Inversion.denominator]
  field_simp
  ring

theorem u_square (r : ℝ) : u r ^ 2 = 1 - z r ^ 2 := by linarith only [circle r]

theorem z_flip (hr : 0 < r) : z (4/r) = -z r := by
  rw [z,z,w,w,den,den]
  field_simp
  ring

theorem u_flip (hr : 0 < r) : u (4/r) = u r := by
  rw [u,u,w,w,den,den]
  field_simp
  ring

theorem w_flip (hr : 0 < r) : w (4/r) = 1-w r := by
  have h := z_flip hr
  unfold z at h
  linarith only [h]

theorem w_balance (hr : 0 < r) : 4/r^2 * w (4/r) = w r := by
  have h := u_flip hr
  rw [u,u] at h
  exact (show 4/r^2 * w (4/r) = (4/r*w (4/r))/r by field_simp).trans
    (by rw [h,mul_div_cancel_left₀ _ hr.ne'])

theorem factor_flip (hr : 0 < r) (d : ℝ) :
    (4/r^2)^d * factor d (4/r) = factor d r := by
  rw [factor_eq,factor_eq,← mul_rpow (by positivity) (w_pos _).le,w_balance hr]

theorem den_deriv (r : ℝ) : HasDerivAt den (r/2) r := by
  refine ((((hasDerivAt_id' r).pow 2).div_const 4).const_add 1).congr_deriv ?_
  norm_num
  ring

theorem w_deriv (r : ℝ) : HasDerivAt w (-u r*w r/2) r := by
  refine ((den_deriv r).inv (den_pos r).ne').congr_deriv ?_
  rw [u,w]
  field_simp [(den_pos r).ne']

theorem z_deriv (r : ℝ) : HasDerivAt z (-u r*w r) r := by
  refine (((w_deriv r).const_mul 2).sub_const 1).congr_deriv ?_
  ring

theorem u_deriv (r : ℝ) : HasDerivAt u (z r*w r) r := by
  refine ((hasDerivAt_id' r).mul (w_deriv r)).congr_deriv ?_
  rw [z,u,w,den]
  field_simp
  ring

theorem factor_deriv (d r : ℝ) :
    HasDerivAt (factor d) (factor d r * (-d/2*u r)) r := by
  refine ((den_deriv r).rpow_const (p := -d) (Or.inl (den_pos _).ne')).congr_deriv ?_
  rw [rpow_sub_one (den_pos _).ne',factor,u,w]
  ring

theorem factor_continuous (d : ℝ) : Continuous (factor d) :=
  continuous_iff_continuousAt.mpr fun r => (factor_deriv d r).continuousAt

theorem z_continuous : Continuous z :=
  continuous_iff_continuousAt.mpr fun r => (z_deriv r).continuousAt

theorem u_continuous : Continuous u :=
  continuous_iff_continuousAt.mpr fun r => (u_deriv r).continuousAt

theorem w_continuous : Continuous w :=
  continuous_iff_continuousAt.mpr fun r => (w_deriv r).continuousAt

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Radial
end
