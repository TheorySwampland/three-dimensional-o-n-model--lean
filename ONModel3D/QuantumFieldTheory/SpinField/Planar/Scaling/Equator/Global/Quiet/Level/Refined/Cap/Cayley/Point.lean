module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Source.Turn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The normalized circle chart carries the exterior of the
unit sphere to the negative spatial half-space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Cayley

open Critical Critical.Interaction Real
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (future)
open Planar.Recovery.Plane.Footprint (planeLift)

def height (x : Point 2) := radius x ^ 2

def pole := Disk.pole 1

def side := sqrt 2 * 1

theorem positive : 0 < side := Disk.circle_pos one_pos

def weight := Disk.factor pole side

def point := Disk.turn pole side

variable {x : Point 2}

theorem upper (hx : x ∈ future) : point x ∈ future := Disk.turn_future _ positive hx

theorem pos (hx : x ∈ future) : 0 < weight x := Disk.factor_pos _ positive hx

theorem square (y : Point 2) : height y = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
  simp only [height,radius,sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  simp [Fin.sum_univ_succ,add_assoc]

theorem shifted (x : Point 2) : height (x - planeLift pole) = height x + 2*x 2 + 1 := by
  rw [square,square]
  change (x 0 - 0)^2 + (x 1 - 0)^2 + (x 2 - -1)^2 = _
  ring

theorem weight_eq (x : Point 2) : weight x = 2/(height x+2*x 2+1) := by
  rw [← shifted,weight,Disk.factor,side,mul_one,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rfl

theorem normalized (hx : x ∈ future) : weight x * (height x+2*x 2+1) = 2 := by
  rw [weight_eq,← shifted,height,div_mul_cancel₀ _ (sq_pos_of_pos (Disk.centre_pos pole hx)).ne']

theorem zero (x : Point 2) : point x 0 = weight x * x 0 := by
  change weight x * (x 0 - 0) + 0 = _
  simp

theorem one (x : Point 2) : point x 1 = weight x * x 1 := by
  change weight x * (x 1 - 0) + 0 = _
  simp

theorem two (x : Point 2) : point x 2 = weight x * (x 2+1) - 1 := by
  change weight x * (x 2 - -1) + -1 = _
  rw [sub_neg_eq_add,sub_eq_add_neg]

theorem axis (hx : x ∈ future) : 2 * point x 2 = weight x * (1-height x) := by
  rw [two]
  linarith only [normalized hx]

theorem image (hx : x ∈ future) : height (point x) = 1 - 2 * weight x * x 2 := by
  have he := congrArg (weight x * ·) (normalized hx)
  rw [square] at he
  rw [square,zero,one,two]
  linarith only [he]

theorem below (hx : x ∈ future) : point x 2 < 0 ↔ 1 < height x := by
  have he := axis hx
  constructor
  · intro h
    have ht := mul_neg_of_pos_of_neg (show (0:ℝ)<2 by norm_num) h
    rw [he] at ht
    exact sub_neg.mp (neg_of_mul_neg_right ht (pos hx).le)
  intro h
  have ht := mul_neg_of_pos_of_neg (pos hx) (sub_neg.mpr h)
  rw [← he] at ht
  exact neg_of_mul_neg_right ht (by norm_num)

theorem outside (hx : x ∈ future) : 1 < height (point x) ↔ x 2 < 0 := by
  have hp := mul_pos two_pos (pos hx)
  rw [image hx]
  constructor
  · intro h
    exact neg_of_mul_neg_right (by linarith only [h]) hp.le
  intro h
  linarith only [mul_neg_of_pos_of_neg hp h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Cayley
