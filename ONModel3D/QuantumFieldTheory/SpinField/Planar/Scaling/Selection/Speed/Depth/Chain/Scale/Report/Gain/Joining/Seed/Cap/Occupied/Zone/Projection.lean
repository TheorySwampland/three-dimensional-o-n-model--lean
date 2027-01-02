module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Belt.Distance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pull a separation test through a stereographic chart using the exact two-point distance. A displacement small relative to the distance to the missing pole costs a fixed multiple in physical units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Zone

open Network Network.Flow Spherical
open Spherical.Mixed (Graph)
open Atlas (chart chart_dist chart_coord coord unit unit_pos)
open Atlas.Gap (pole_sq)
open QFTInfra.Foundation (Point)
open Real (sqrt)
open scoped Classical

local notation "len" => QFTInfra.Foundation.radius

variable {z p : Atlas.Space} {x y : Point 2} {a : ℝ}

theorem pole (hz : ‖z‖ = 1) (x : Point 2) :
    dist (chart z x) (-z) = 2*sqrt (unit x) := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity),pole_sq hz,mul_pow,Real.sq_sqrt (unit_pos _).le]
  ring

theorem small_pull (hz : ‖z‖ = 1) (ha : 0 ≤ a)
    (hx : 16*a ≤ dist (chart z x) (-z)) (hy : unit x * len (x-y) ≤ 8*a) :
    dist (chart z x) (chart z y) ≤ 16*a := by
  have he : dist (chart z x) (chart z y) * sqrt (unit x) =
      unit x * len (x-y) * sqrt (unit y) := by
    rw [chart_dist,Real.sqrt_mul (unit_pos _).le]
    rw [show sqrt (unit x) * sqrt (unit y) * len (x-y) * sqrt (unit x) =
      sqrt (unit x)^2 * len (x-y) * sqrt (unit y) by ring,Real.sq_sqrt (unit_pos _).le]
  rw [pole hz] at hx
  have hd := he.trans_le (mul_le_mul_of_nonneg_right hy (Real.sqrt_nonneg _))
  have ht : dist (chart z x) (chart z y) ≤ sqrt (unit y) := by
    apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr (unit_pos x))
    linarith only [hd,mul_le_mul_of_nonneg_right hx (Real.sqrt_nonneg (unit y))]
  have h := dist_triangle (chart z y) (chart z x) (-z)
  rw [dist_comm (chart z y) (chart z x),pole hz,pole hz] at h
  have hq : sqrt (unit y) ≤ 2 * sqrt (unit x) := by linarith only [h,ht]
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr (unit_pos x))
  linarith only [hd,mul_le_mul_of_nonneg_left hq ha]

theorem target (hz : ‖z‖ = 1) (hp : ‖p‖ = 1) (hx : len x ≤ 2)
    (h : dist p (chart z x) ≤ 1/4) :
    chart z (coord z p) = p ∧ len (x-coord z p) ≤ 4*dist p (chart z x) := by
  have hu : 1/2 ≤ unit x := by
    convert Atlas.unit_lower (K := 1) x (by linarith only [hx]) using 1
    norm_num
  have he : 5/4 ≤ dist (chart z x) (-z) := by
    rw [← sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 5/4) dist_nonneg,pole_sq hz]
    linarith only [hu]
  have hd : 1 ≤ dist p (-z) := by
    linarith only [he,h,dist_triangle_left (chart z x) (-z) p]
  have hc := chart_coord hz hp (dist_pos.mp (zero_lt_one.trans_le hd))
  have hv : 1/4 ≤ unit (coord z p) := by
    have hb := pow_le_pow_left₀ zero_le_one hd 2
    rw [← hc,pole_sq hz] at hb
    linarith only [hb]
  have hw : 1/4 ≤ sqrt (unit x * unit (coord z p)) := by
    rw [← sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 1/4) (Real.sqrt_nonneg _),
      Real.sq_sqrt (mul_pos (unit_pos _) (unit_pos _)).le]
    linarith only [mul_le_mul hu hv (by norm_num) (unit_pos _).le]
  refine ⟨hc,?_⟩
  have h₁ := chart_dist z x (coord z p)
  rw [hc,dist_comm] at h₁
  linarith only [h₁,mul_le_mul_of_nonneg_right hw (Mobius.radius_nonneg (x-coord z p))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Zone
end
