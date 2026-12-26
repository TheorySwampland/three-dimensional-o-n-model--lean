module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spatial.Grid

/-! On the mesh with index j+3 a unit annulus lies inside the lattice
band at index j. The same rounding leaves room for a fixed smaller
dyadic width around each same-sign pair. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad

open Filter QFTInfra.Foundation
open NonGaussian.Harmonic.Spatial (point grid_limit point_dist)
open Scaling.Collision (norm_le_radius)
open Scaling.Collision.Ring (radius_le_two_norm)
open scoped Topology

variable {x y : Point 2} {m : ℕ}

theorem distance_limit (x y : Point 2) :
    Tendsto (fun j => ‖site j x - site j y‖ / (8 * (2:ℝ)^j)) atTop (𝓝 ‖x-y‖) := by
  have hp (p : Point 2) :
      Tendsto (fun j => point (j+3) (site j p)) atTop (𝓝 p) :=
    grid_limit (tendsto_add_atTop_nat 3) tendsto_const_nhds
  rw [← dist_eq_norm]
  refine ((hp x).dist (hp y)).congr fun j => ?_
  rw [point_dist, dist_eq_norm, pow_add, mul_comm ((2:ℝ)^j)]
  norm_num

theorem band (h : Range 1 x y) :
    ∀ᶠ j in atTop, Split.Band j (site j x) (site j y) := by
  have hl : 1/8 < ‖x-y‖ := by
    linarith only [h.1.trans (radius_le_two_norm (x-y))]
  have hu : ‖x-y‖ < 8 := by
    linarith only [(norm_le_radius (x-y)).trans h.2]
  filter_upwards [(distance_limit x y).eventually_const_le hl,
    (distance_limit x y).eventually_le_const hu] with j hlo hhi
  exact ⟨by linarith only [(le_div_iff₀ (by positivity)).mp hlo],
    by linarith only [(div_le_iff₀ (by positivity)).mp hhi]⟩

theorem width (h : (2:ℝ)^m * (32 * d x y) ≤ 2) :
    ∀ᶠ j in atTop, ‖site j x - site j y‖ ≤ (2:ℝ)^(j-m) := by
  have hd : ‖x-y‖ ≤ d x y := norm_le_radius _
  have ht : (2:ℝ)^m * (8 * ‖x-y‖) < 1 := by
    linarith only [h,mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ (2:ℝ)^m)]
  have hl := ((distance_limit x y).const_mul 8).const_mul ((2:ℝ)^m)
  filter_upwards [hl.eventually_le_const ht,eventually_ge_atTop m] with j hj hm
  rw [← mul_le_mul_iff_right₀ (by positivity : 0 < (2:ℝ)^m),
    ← pow_add, Nat.add_sub_of_le hm]
  rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ (by positivity)] at hj
  linarith only [hj]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad
