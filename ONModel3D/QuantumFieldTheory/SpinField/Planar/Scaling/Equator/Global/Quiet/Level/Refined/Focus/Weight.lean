module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Focus.Gap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At length scale R squared, the inverted density is dominated
by a common spherical weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Focus

open Critical Filter MeasureTheory Real Set
open Critical.Interaction (radius)
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (future)
open Planar.Recovery.Plane.Footprint (planeLift)
open Disk (pole circle_pos turn factor turn_radius factor_pos centre_pos)
open Inversion (denominator denominator_pos density density_eq)
open scoped Topology ContDiff

variable {R Δ d A : ℝ} {x : Point 2} {F : Point 2 → ℝ}

def affine (R : ℝ) (z : Point 2) := planeLift (pole R) + R^2 • z

theorem pole_square (R : ℝ) : radius (planeLift (pole R))^2 = R^2 := by
  simp [radius,Fin.sum_univ_succ,
    planeLift,pole]
  exact sq_sqrt (sq_nonneg R)

theorem comparison (hR : 0 < R) (hr : R ≤ 1) {z : Point 2} (hx : affine R z ∈ future) :
    factor (pole R) (sqrt 2*R) (affine R z) * denominator z ≤
      (6/R^2) * denominator (turn (pole R) (sqrt 2*R) (affine R z)) := by
  let y := turn (pole R) (sqrt 2*R) (affine R z)
  have hu : radius (affine R z - planeLift (pole R)) = R^2 * radius z := by
    rw [affine,add_sub_cancel_left,Stress.Geometry.interaction_radius,
      Stress.Geometry.radius_smul (sq_nonneg _),← Stress.Geometry.interaction_radius]
  have hp := centre_pos (pole R) hx
  rw [hu] at hp
  have hz := pos_of_mul_pos_right hp (sq_nonneg _)
  have h₁ : factor (pole R) (sqrt 2*R) (affine R z) * denominator z ≤
      (2/R^2) * denominator (y-planeLift (pole R)) := by
    unfold y
    rw [denominator,denominator,turn_radius _ (circle_pos hR) hx,factor,hu,
      mul_pow (sqrt 2) R,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    field_simp
    linarith only [sq_nonneg (radius z)]
  have ht : denominator (y-planeLift (pole R)) ≤ 3 * denominator y := by
    refine (Inversion.translate _ _).trans (mul_le_mul_of_nonneg_right ?_ (denominator_pos _).le)
    rw [pole_square]
    linarith only [pow_le_pow_left₀ hR.le hr 2]
  refine h₁.trans ((mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2/R^2)).trans_eq ?_)
  change _ = 6/R^2 * denominator y
  ring

theorem weighted (hR : 0 < R) (hr : R ≤ 1) (hd : 0 ≤ d) (h : Upper d A F) (hA : 0 ≤ A)
    (z : Point 2) :
    source R d F (affine R z) ≤ (A*(6/R^2)^d) * Sphere.weight d z := by
  by_cases hx : affine R z ∈ future
  · let y := turn (pole R) (sqrt 2*R) (affine R z)
    have hf := factor_pos (pole R) (circle_pos hR) hx
    have hv := denominator_pos y
    have hz := denominator_pos z
    have ha : 0 < 6/R^2 := by positivity
    rw [source,density_eq _ _ _ _ _ hx]
    refine (mul_le_mul_of_nonneg_left (h.le _) (rpow_nonneg hf.le d)).trans ?_
    rw [mul_left_comm,mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hA
    change (factor (pole R) (sqrt 2*R) (affine R z))^d * denominator y ^ (-d) ≤
      (6/R^2)^d * denominator z^(-d)
    rw [rpow_neg hv.le,rpow_neg hz.le,← div_eq_mul_inv,← div_eq_mul_inv,
      ← div_rpow hf.le hv.le,← div_rpow ha.le hz.le]
    exact rpow_le_rpow (div_pos hf hv).le ((div_le_div_iff₀ hv hz).mpr (comparison hR hr hx)) hd
  rw [source,density,indicator_of_notMem hx]
  exact mul_nonneg (by positivity) (Sphere.weight_pos _ _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Focus
