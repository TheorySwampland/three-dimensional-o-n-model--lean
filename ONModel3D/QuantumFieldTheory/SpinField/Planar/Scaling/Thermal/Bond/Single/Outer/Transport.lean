module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer.Density

/-! Collect the three scale changes before computing the exterior reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open NonGaussian (betaChi)
open QFTInfra.CFT QFTInfra.Foundation Stress.Geometry
open scoped Topology InnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ e a : ℝ} {A H : Infrared.Dipole}
    {hg : Dose.Leg.Geometry K Δ}
open Dose.Recovery (candidate)
open Equator.Law (dimension)
open Equator.Rigid (Measured Growth normalizedKernel)
open Bond.Stationary (spinLaw)
open Infrared Infrared.Correlation
open QFTInfra.Foundation Pulse


theorem place_distance (u : Plane) (s : Spacing) :
    distancePower e (place s u) =
      (((16:ℝ)^e)^2)⁻¹ * distancePower e (s.val • u - anchor) := by
  let v := s.val • u - anchor
  change distancePower e ((16:ℝ) • v) = _ * distancePower e v
  rw [distancePower,Pi.smul_apply,Pi.smul_apply,radius_smul (by norm_num : (0:ℝ) ≤ 16),
    radius_smul (by norm_num : (0:ℝ) ≤ 16),mul_mul_mul_comm,
    Real.mul_rpow (by norm_num) (show 0 ≤ radius (v 0) * radius (v 1) from
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 16) (by norm_num),mul_inv,distancePower]
  rw [sq]

theorem transported (X : Pulse) (s : Spacing) :
    let Y := magnify Δ e (X.scale Δ e s)
    Y.gain * exterior hg e Y.pair =
      X.gain * ‖Channel.ground hg e‖ *
        ∫ u, distancePower e (s.val • u - anchor) * weight Δ e X.pair u := by
  intro Y
  have hp : 0 < s.val := s.property
  rw [exterior,← place_integral s]
  have he : ∀ u, (16*s.val)^6 *
      (distancePower e (place s u) * weight Δ e Y.pair (place s u)) =
      (((16:ℝ)^e)^2)⁻¹ * (16*s.val)^e *
        (distancePower e (s.val • u - anchor) * weight Δ e X.pair u) := by
    intro u
    unfold Y
    rw [place_distance,shifted_weight]
    field_simp
  rw [funext he,integral_const_mul]
  change (16:ℝ)^(- -e) * (s.val^(-e) * X.gain) * _ = _
  rw [neg_neg,Real.rpow_neg hp.le,Real.mul_rpow (by norm_num) hp.le]
  have hh := Real.rpow_pos_of_pos hp e
  have hk := Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 16) e
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer
end
