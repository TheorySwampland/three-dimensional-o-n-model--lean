module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Source.Turn
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A circle inversion changes the spherical density by a bounded
factor. Compare the spherical denominator at a point and its translate
on each side of the inversion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Inversion

open Critical.Interaction (radius)
open Real Set Disk
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (future)
open Planar.Recovery.Plane.Footprint (planeLift)

variable {x : Point 2} {s d : ℝ}

/-- The reciprocal of the spherical scale. -/
def denominator (x : Point 2) : ℝ := 1 + radius x ^ 2 / 4

theorem denominator_pos (x : Point 2) : 0 < denominator x := by
  unfold denominator
  positivity

theorem translate (x a : Point 2) :
    denominator (x-a) ≤ (2 + radius a^2) * denominator x := by
  have hd : radius (x-a)^2 ≤ 2 * radius x^2 + 2 * radius a^2 := by
    simp only [radius,sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Pi.sub_apply]
    linarith only [sq_nonneg (x i + a i)]
  unfold denominator
  nlinarith only [hd,sq_nonneg (radius a),mul_nonneg (sq_nonneg (radius a)) (sq_nonneg (radius x))]

theorem transfer (x a : Point 2) :
    denominator x ≤ (2 + radius a^2) * denominator (x-a) := by
  have h := translate (x-a) (-a)
  have he : radius (-a) = radius a := by simp [radius]
  rwa [sub_neg_eq_add,sub_add_cancel,he] at h

def distortion (w : ℂ) (s : ℝ) : ℝ :=
  (2 + radius (planeLift w)^2)^2 * (4/s^2 + s^2/4)

theorem distortion_pos (w : ℂ) (hs : 0 < s) : 0 < distortion w s := by
  unfold distortion
  positivity

theorem central (w : ℂ) (hs : 0 < s) (hx : x ∈ future) :
    factor w s x * denominator (x-planeLift w) ≤
      (4/s^2 + s^2/4) * denominator (turn w s x - planeLift w) := by
  have he : factor w s x * denominator (x-planeLift w) =
      radius (turn w s x - planeLift w)^2 / s^2 + s^2/4 := by
    rw [turn_radius w hs hx,factor,denominator]
    field_simp [(centre_pos w hx).ne']
  rw [he,denominator]
  have hh := sq_nonneg (radius (turn w s x - planeLift w))
  have hh' : 0 < 4/s^2 := by positivity
  rw [mul_add,mul_one,add_mul]
  have h₁ : 4/s^2 * (radius (turn w s x - planeLift w)^2 / 4) =
      radius (turn w s x - planeLift w)^2 / s^2 := by ring
  linarith only [h₁,hh',mul_nonneg (div_nonneg (sq_nonneg s) (by norm_num : (0:ℝ) ≤ 4))
    (div_nonneg hh (by norm_num : (0:ℝ) ≤ 4))]

theorem compare (w : ℂ) (hs : 0 < s) (hx : x ∈ future) :
    factor w s x * denominator x ≤ distortion w s * denominator (turn w s x) := by
  let a := planeLift w
  let B := 2 + radius a^2
  have hB : 0 < B := by unfold B; positivity
  calc factor w s x * denominator x ≤ factor w s x * (B * denominator (x-a)) :=
        mul_le_mul_of_nonneg_left (transfer x a) (factor_pos w hs hx).le
    _ = B * (factor w s x * denominator (x-a)) := mul_left_comm _ _ _
    _ ≤ B * ((4/s^2 + s^2/4) * denominator (turn w s x - a)) :=
        mul_le_mul_of_nonneg_left (central w hs hx) hB.le
    _ ≤ B * ((4/s^2 + s^2/4) * (B * denominator (turn w s x))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (translate (turn w s x) a) (by positivity)) hB.le
    _ = _ := by unfold distortion B a; ring

theorem turn_weight (w : ℂ) (hs : 0 < s) (hd : 0 ≤ d) (hx : x ∈ future) :
    (factor w s x) ^ d * Sphere.weight d (turn w s x) ≤
      (distortion w s) ^ d * Sphere.weight d x := by
  have hp := factor_pos w hs hx
  have hD := distortion_pos w hs
  have h₁ := denominator_pos x
  have h₂ := denominator_pos (turn w s x)
  change (factor w s x)^d * (denominator (turn w s x))^(-d) ≤
    (distortion w s)^d * (denominator x)^(-d)
  rw [rpow_neg h₂.le,rpow_neg h₁.le,← div_eq_mul_inv,← div_eq_mul_inv,
    ← div_rpow hp.le h₂.le,← div_rpow hD.le h₁.le]
  exact rpow_le_rpow (div_pos hp h₂).le ((div_le_div_iff₀ h₂ h₁).mpr (compare w hs hx)) hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Inversion
end
