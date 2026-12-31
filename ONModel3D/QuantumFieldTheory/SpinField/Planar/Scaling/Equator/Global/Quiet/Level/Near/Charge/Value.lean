module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Charge.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Charge.Primitive
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The cap reading of the corrected inner energy equals the
geometric charge, with exactly the original pressure and strength. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Charge

open Critical Filter MeasureTheory Real Set
open Critical.Interaction (radius)
open QFTInfra.Foundation (Point)
open Selection.Letter.Packet.Field.Plane (zeroMirror)
open Loop.Source (strength)
open Radial (u w z)
open Split (smoothPart inside face flux)
open scoped Topology

variable {Q : FieldLaw 2} {c Δ θ T A v t : ℝ}
    {hu : Stress.UnitCovariance (Q.map fun w => v • w) Δ}

theorem cap_deriv (d : ℝ) (hc : |c| < 1) (ht : |t| ≤ 1) :
    deriv (cap d c) t = -d*c * cap d c t / (1+c*t) := by
  have hp := denominator hc ht
  have h := (((hasDerivAt_id' t).const_mul c).const_add 1).rpow_const (p := -d) (Or.inl hp.ne')
  refine h.deriv.trans ?_
  rw [cap,rpow_sub_one hp.ne']
  ring

theorem factor_balance (Δ r : ℝ) :
    Radial.factor (3-Δ-1) r * Radial.factor Δ r = w r^2 := by
  rw [Radial.factor_eq,Radial.factor_eq,← rpow_add (Radial.w_pos r),show 3-Δ-1+Δ = 2 by ring,
    show w r^(2:ℝ) = w r^2 from rpow_natCast _ 2]

theorem cap_balance (Δ : ℝ) (hc : |c| < 1) (ht : |t| ≤ 1) :
    cap (3-Δ) c t * cap Δ c t = ((1+c*t)^3)⁻¹ := by
  have hp := denominator hc ht
  rw [cap,cap,← rpow_add hp,show -(3-Δ)+ -Δ = -3 by ring,rpow_neg hp.le,
    show (1+c*t)^(3:ℝ) = (1+c*t)^3 from rpow_natCast _ 3]

theorem price_product (Δ : ℝ) (hc : |c| < 1) (r : ℝ) :
    r * smoothPart (3-Δ) (cap (3-Δ) c) r * Radial.factor Δ r * cap Δ c (z r) =
      radialPrice (3-Δ) c r / 4 := by
  let d := 3-Δ
  have ht := Radial.z_abs r
  let L := ((2-d*u r)*z r - d*c*(u r-1)*u r^2/(1+c*z r))
  have he : smoothPart d (cap d c) r =
      Radial.factor (d-1) r / 4 * cap d c (z r) * L := by
    rw [smoothPart,cap_deriv d hc ht]
    unfold L
    ring
  calc
    _ = r * (Radial.factor (3-Δ-1) r * Radial.factor Δ r) / 4 *
        (cap (3-Δ) c (z r) * cap Δ c (z r)) * L := by
      rw [show smoothPart (3-Δ) (cap (3-Δ) c) r = _ from he]
      unfold d
      ring
    _ = _ := by
      rw [factor_balance,cap_balance Δ hc ht,radialPrice]
      unfold L d u
      ring

theorem ball (hθ : θ ∈ Ioo 0 π) (hc : |cos θ| < 1) (Δ T p : ℝ) :
    let U := strength (1/(3-Δ)) T θ
    let F := inside (3-Δ) U (cap (3-Δ) (cos θ))
    (∫ x, F x * magnetic Δ (tan (θ/2))⁻¹ p x) =
      π * T * p * sin θ ^ 3 * ((3-(3-Δ))/(3*(1+cos θ)^2)) := by
  intro U F
  let d := 3-Δ
  let c := cos θ
  let G := fun r => U * face d (cap d c) r / r *
    (sin θ^Δ * Radial.factor Δ r * cap Δ c (z r) * p)
  have he (x : Point 2) : F x * magnetic Δ (tan (θ/2))⁻¹ p x = G (radius x) := by
    rw [magnetic_cap hθ]
    unfold G
    rw [Radial.z_axis]
    rfl
  have hv (r : ℝ) (hr : 0 < r) :
      r^2 * G r = U*sin θ^Δ*p/4 * (Iio 2).indicator (radialPrice d c) r := by
    by_cases hh : r < 2
    · rw [indicator_of_mem (show r ∈ Iio (2:ℝ) from hh)]
      apply Eq.trans (b := U*sin θ^Δ*p *
        (r*smoothPart d (cap d c) r * Radial.factor Δ r * cap Δ c (z r)))
      · unfold G
        rw [face,ite_eq_left hh]
        field_simp
      rw [show r*smoothPart d (cap d c) r * Radial.factor Δ r * cap Δ c (z r) =
        radialPrice d c r / 4 from price_product Δ hc r]
      ring
    unfold G
    rw [face,ite_eq_right hh,indicator_of_notMem (show r ∉ Iio (2:ℝ) from hh)]
    ring
  have hs := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hu' : U*sin θ^Δ = T*sin θ^3 := by
    rw [show U = T*sin θ^((1/(3-Δ))⁻¹) from rfl,one_div,inv_inv,mul_assoc,
      ← rpow_add hs,sub_add_cancel,show sin θ^(3:ℝ) = sin θ^3 from rpow_natCast _ 3]
  simp_rw [he]
  rw [Slice.volume_formula,setIntegral_congr_fun measurableSet_Ioi hv,
    integral_const_mul,setIntegral_indicator measurableSet_Iio,Ioi_inter_Iio,
    price_integral d hc,hu']
  unfold d
  ring

theorem value (hc : Stress.ConformalLaw (Q.map fun w => v • w) Δ)
    (hr : FirstZero.RegularLaw (Q.map fun w => v • w))
    (hz : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure)
    (hΔ : Δ ∈ Ioo (0:ℝ) 1) (hT : 0 < T) (hθ : θ ∈ Ioo 0 π)
    (a : Split.Reading hu A (strength (1/(3-Δ)) T θ) (cap (3-Δ) (cos θ))) :
    flux a = charge (Sphere.free hu) Δ T θ := by
  have hs := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have ht := tan_pos_of_pos_of_lt_pi_div_two (half_pos hθ.1) (by linarith only [hθ.2])
  have hcos : |cos θ| < 1 := by
    nlinarith only [sq_pos_of_pos hs,sin_sq_add_cos_sq θ,sq_abs (cos θ)]
  have hd : 3-Δ ∈ Ioc (3/2:ℝ) 3 := ⟨by linarith only [hΔ.2],by linarith only [hΔ.1]⟩
  have hU : 0 < strength (1/(3-Δ)) T θ := mul_pos hT (rpow_pos_of_pos hs _)
  have hy : Density.Bulk hu (Strong.dilated Δ (tan (θ/2))⁻¹ (fun x => T * Sphere.weight (3-Δ) x)) a.X :=
    (congrArg (fun F => Density.Bulk hu F a.X) (scaled_cap hθ Δ T)).mpr a.bulk
  have h := eval_scaled hc hr hz (MirrorCap.Shift.dimension hΔ) hT.le (inv_pos.mpr ht) hy a.law
    (Split.inside_integrable hd hU (Radial.regular_cap hcos (3-Δ)))
  rw [flux,h,ball hθ hcos,charge]
  have hp := one_add hcos
  have h₁ : sin θ ^ 4 = (1-cos θ)^2 * (1+cos θ)^2 := by
    rw [← mul_pow,show (1-cos θ)*(1+cos θ) = sin θ^2 by linarith only [sin_sq_add_cos_sq θ]]
    ring
  have hπ := Real.pi_pos
  field_simp
  rw [h₁]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Charge
