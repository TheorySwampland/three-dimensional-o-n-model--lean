module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Radial.Value
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At the seam the two corrected time energies have a common
value. Their difference on the inner disk factors as 1/r times
a continuous function vanishing at the seam. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Split

open Real Set
open Critical.Interaction (radius)
open QFTInfra.Foundation (Point)
open Radial (u w z den term drift raw slope Regular)

variable {d U r : ℝ} {f : ℝ → ℝ}

def coefficient (d : ℝ) (f : ℝ → ℝ) (r : ℝ) :=
  (2/r-d*(u r+z r)/2)*f (z r) + (u r^2/2-u r*w r)*deriv f (z r)

def smoothPart (d : ℝ) (f : ℝ → ℝ) (r : ℝ) :=
  Radial.factor (d-1) r / 4 * ((2-d*u r)*z r*f (z r) + (u r-1)*u r^2*deriv f (z r))

def face (d : ℝ) (f : ℝ → ℝ) (r : ℝ) :=
  if r < 2 then smoothPart d f r else 0

def inside (d U : ℝ) (f : ℝ → ℝ) (x : Point 2) :=
  U * face d f (radius x) / radius x

theorem term_eq (d U : ℝ) (f : ℝ → ℝ) (r : ℝ) :
    term d U f r = U * Radial.factor d r / 4 * coefficient d f r := by
  unfold term coefficient Radial.slope raw drift
  ring

theorem coefficient_flip (d : ℝ) (hf : Regular f) (hr : 0 < r) :
    coefficient d f r - coefficient d (reverse f) (4/r) =
      (2/r-r/2-d*z r)*f (z r) + (u r-1)*u r*deriv f (z r) := by
  rw [coefficient,coefficient,hf.reverse_deriv (Radial.z_abs _),reverse,
    Radial.z_flip hr,Radial.u_flip hr,Radial.w_flip hr,neg_neg,
    show 2/(4/r) = r/2 by field_simp; norm_num]
  ring

theorem smooth_flip (d U : ℝ) (hf : Regular f) (hr : 0 < r) :
    U * Radial.factor d r / 4 * (coefficient d f r - coefficient d (reverse f) (4/r)) =
      U * smoothPart d f r / r := by
  have h₁ : Radial.factor (d-1) r = Radial.factor d r / w r := by
    rw [Radial.factor_eq,Radial.factor_eq,rpow_sub_one (Radial.w_pos _).ne']
  have h₂ : (2/r-r/2)*u r = 2*z r := by
    rw [u,z,w,den]
    field_simp
    ring
  rw [coefficient_flip d hf hr,smoothPart,h₁]
  have hu := Radial.u_pos hr
  have hw := Radial.w_pos r
  rw [show U*(Radial.factor d r / w r / 4 *
      ((2-d*u r)*z r*f (z r)+(u r-1)*u r^2*deriv f (z r)))/r =
      U * Radial.factor d r / 4 * (((2-d*u r)*z r*f (z r)+
        (u r-1)*u r^2*deriv f (z r))/u r) by
      rw [u]; field_simp]
  refine congrArg (U * Radial.factor d r / 4 * ·) ((eq_div_iff hu.ne').mpr ?_)
  linear_combination f (z r) * h₂

theorem seam (d : ℝ) (f : ℝ → ℝ) : smoothPart d f 2 = 0 := by
  norm_num [smoothPart,u,z,w,den]

def edge (x : ℝ) : ℝ := if x < 0 then 1 else if x = 0 then 1/2 else 0

theorem edge_complement (x : ℝ) : edge x + edge (-x) = 1 := by
  rcases lt_trichotomy x 0 with h|rfl|h
  · simp [edge,h,not_lt.mpr (neg_nonneg.mpr h.le),h.ne]
  · norm_num [edge]
  simp [edge,h,not_lt.mpr h.le,h.ne']

theorem edge_radial (hr : 0 < r) (d U : ℝ) (hf : Regular f) :
    edge (-z r) * (U * Radial.factor d r / 4 *
      (coefficient d f r - coefficient d (reverse f) (4/r))) =
      U * face d f r / r := by
  rw [smooth_flip d U hf hr,face]
  rcases lt_trichotomy r 2 with h|rfl|h
  · have hp : 0 < z r := by
      rw [z,w,sub_pos,← div_eq_mul_inv,one_lt_div (Radial.den_pos r),den]
      nlinarith only [hr,h]
    rw [ite_eq_left h,edge,ite_eq_left (neg_neg_of_pos hp),one_mul]
  · rw [seam,ite_eq_right (lt_irrefl _)]
    ring
  have hn : z r < 0 := by
    rw [z,w,sub_neg,← div_eq_mul_inv,div_lt_one (Radial.den_pos r),den]
    nlinarith only [h]
  have hp := neg_pos.mpr hn
  rw [ite_eq_right h.not_gt,edge,ite_eq_right hp.not_gt,ite_eq_right hp.ne']
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Split
end
