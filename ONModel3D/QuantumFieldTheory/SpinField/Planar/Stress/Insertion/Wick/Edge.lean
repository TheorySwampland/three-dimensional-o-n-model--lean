module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Wick.Matching
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Chart
import UniqueCFT.Conformal.LowOrderInversion

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Geometry
open Filter MeasureTheory
open scoped Topology ContDiff

open Scaling NonGaussian NonGaussian.Pairing
open QFTInfra.Field.CorrelationFunction

namespace Insertion.Wick

/-! Edge weights after radial reflection. For a cross edge the separation
from the sphere gives one factor of the single-leg power at each endpoint. -/

open Radial

variable {r Δ : ℝ} {u v : Point 2}

private theorem radius_triangle (x y : Point 2) :
    radius x ≤ radius (x - y) + radius y := by
  have he (z : Point 2) : radius z = ‖WithLp.toLp 2 z‖ := by
    simp [radius, EuclideanSpace.norm_eq]
  simp only [he, WithLp.toLp_sub]
  exact norm_le_norm_sub_add _ _

private theorem kelvin_distance (hu : u ≠ 0) (hv : v ≠ 0) :
    radius (inversion u - inversion v) = radius (u - v) / (radius u * radius v) :=
  UniqueCFT.radius_sub_inversion hu hv

private theorem kelvin_cancel (Δ : ℝ) (hu : u ≠ 0) (hv : v ≠ 0) :
    radius (inversion u) ^ (2 * Δ) * radius (inversion v) ^ (2 * Δ) *
      radius (inversion u - inversion v) ^ (-2 * Δ) = radius (u-v) ^ (-2 * Δ) := by
  have hp := radius_pos hu
  have hq := radius_pos hv
  have hn := (Real.rpow_pos_of_pos hp (2 * Δ)).ne'
  have hm := (Real.rpow_pos_of_pos hq (2 * Δ)).ne'
  rw [kelvin_distance hu hv, inv_radius hu, inv_radius hv, Real.inv_rpow hp.le,
    Real.inv_rpow hq.le, Real.div_rpow (show 0 ≤ radius (u-v) from Real.sqrt_nonneg _)
      (mul_pos hp hq).le, Real.mul_rpow hp.le hq.le, neg_mul,
    Real.rpow_neg hp.le, Real.rpow_neg hq.le]
  field_simp

theorem dilation_cancel (Δ : ℝ) (hr : 0 < r) (u : Point 2) :
    r ^ Δ * r ^ Δ * radius (r • u) ^ (-2 * Δ) = radius u ^ (-2 * Δ) := by
  have hp : 0 ≤ radius u := Real.sqrt_nonneg _
  rw [← Real.rpow_add hr, ← two_mul, radius_smul hr.le, Real.mul_rpow hr.le hp,
    ← mul_assoc, ← Real.rpow_add hr, show 2 * Δ + -2 * Δ = 0 by ring,
    Real.rpow_zero, one_mul]

theorem outer_edge (Δ : ℝ) (hr : 0 < r) (u v : Point 2) :
    r ^ Δ * r ^ Δ * radius (r • u - r • v) ^ (-2 * Δ) =
      radius (u - v) ^ (-2 * Δ) := by
  rw [← smul_sub, dilation_cancel Δ hr]

theorem inner_edge (Δ : ℝ) (hr : 0 < r) (hu : u ≠ 0) (hv : v ≠ 0) :
    (r ^ Δ * radius (inversion (r • u)) ^ (2 * Δ)) *
      (r ^ Δ * radius (inversion (r • v)) ^ (2 * Δ)) *
      radius (inversion (r • u) - inversion (r • v)) ^ (-2 * Δ) =
      radius (u - v) ^ (-2 * Δ) := by
  rw [mul_mul_mul_comm, mul_assoc, kelvin_cancel Δ (smul_ne_zero hr.ne' hu)
    (smul_ne_zero hr.ne' hv), outer_edge Δ hr]

theorem cross_edge (hΔ : 0 < Δ) (hr : 0 < r)
    (hu : 2 ≤ r * radius u) (hv : 2 ≤ r * radius v) :
    r ^ Δ * (r ^ Δ * radius (inversion (r • v)) ^ (2 * Δ)) *
      radius (r • u - inversion (r • v)) ^ (-2 * Δ) ≤
        radius u ^ (-Δ) * radius v ^ (-Δ) := by
  have hu' : 0 < radius u := pos_of_mul_pos_right (by linarith : 0 < r * radius u) hr.le
  have hv' : 0 < radius v := pos_of_mul_pos_right (by linarith : 0 < r * radius v) hr.le
  have hn : r • v ≠ 0 := by
    intro he
    have ht : 2 ≤ radius (r • v) := by rwa [radius_smul hr.le]
    rw [he] at ht
    norm_num [radius] at ht
  let d := radius (r • u - inversion (r • v))
  have hd : r * radius u / 2 ≤ d := by
    have he := radius_triangle (r • u) (inversion (r • v))
    rw [radius_smul hr.le, inv_radius hn, radius_smul hr.le] at he
    have h1 := (inv_lt_one_of_one_lt₀ (by linarith : 1 < r * radius v))
    unfold d
    linarith
  have hd' : 0 < d := (half_pos (mul_pos hr hu')).trans_le hd
  have hs : radius u * radius v ≤ (radius v * d) ^ 2 := by
    have hh := mul_le_mul_of_nonneg_left
      (one_le_mul_of_one_le_of_one_le
        (show (1 : ℝ) ≤ r * radius u / 2 by linarith)
        (show (1 : ℝ) ≤ r * radius v / 2 by linarith))
      (mul_pos hu' hv').le
    calc
      _ ≤ (radius v * (r * radius u / 2)) ^ 2 := by linarith only [hh]
      _ ≤ _ := by gcongr
  have hk : radius (inversion (r • v)) ^ (2 * Δ) = radius (r • v) ^ (-2 * Δ) := by
    rw [inv_radius hn, neg_mul, Real.inv_rpow (radius_pos hn).le, Real.rpow_neg (radius_pos hn).le]
  rw [hk, ← mul_assoc, dilation_cancel Δ hr v]
  calc
    _ = ((radius v * d) ^ 2) ^ (-Δ) := by
      rw [← Real.rpow_natCast_mul (mul_pos hv' hd').le,
        Real.mul_rpow hv'.le hd'.le, show (2 : ℕ) * (-Δ) = (-2 : ℝ) * Δ by push_cast; ring]
    _ ≤ (radius u * radius v) ^ (-Δ) :=
      Real.rpow_le_rpow_of_nonpos (mul_pos hu' hv') hs (neg_nonpos.mpr hΔ.le)
    _ = _ := Real.mul_rpow hu'.le hv'.le

end Insertion.Wick

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
