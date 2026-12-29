module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer.Strength

/-! Inversion converts the physical singlet coefficient into two separation powers and an exterior radial weight. -/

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

open Reheat.Reconstruction.Moment (weight_pos)

variable {u v : Plane}

theorem coupled_simp (hu : Small u) :
    coupling Δ e u = radius (u 0 - u 1)^(e-2*Δ) * ((2:ℝ)^e)⁻¹ := by
  have hp := radius_pos (sub_ne_zero.mpr (hu.good.1.ne (by decide : (0:Fin 2) ≠ 1)))
  rw [coupling,chord,Correlation.offset,radius_smul (by norm_num : (0:ℝ) ≤ 1/2),
    Real.mul_rpow (by norm_num) hp.le,one_div,Real.inv_rpow zero_le_two,
    Real.rpow_sub hp,neg_mul,Real.rpow_neg hp.le]
  ring

def distancePower (e : ℝ) (u : Plane) := ((radius (u 0) * radius (u 1))^e)⁻¹

theorem outer_eq (hs : Shell u v) :
    Pair.prefactor Δ u * radius (inverted u 0 - inverted u 1)^(e-2*Δ) =
    distancePower e u * radius (u 0 - u 1)^(e-2*Δ) := by
  have hu := radius_pos (hs.ne 0)
  have hv := radius_pos (hs.ne 1)
  have hi : radius (inverted u 0 - inverted u 1) =
      radius (u 0 - u 1) / (radius (u 0) * radius (u 1)) :=
    UniqueCFT.radius_sub_inversion (hs.ne 0) (hs.ne 1)
  rw [Pair.prefactor,Fin.prod_univ_two,hi,
    Real.div_rpow (show 0 ≤ radius (u 0 - u 1) from Real.sqrt_nonneg _) (mul_pos hu hv).le,
    Real.rpow_sub (mul_pos hu hv),← Real.mul_rpow hu.le hv.le,distancePower]
  have hp := Real.rpow_pos_of_pos (mul_pos hu hv) e
  have hq := Real.rpow_pos_of_pos (mul_pos hu hv) (2*Δ)
  field_simp

theorem coefficient_eq (hg : Dose.Leg.Geometry K Δ) (hs : Shell u v) :
    coefficient hg e u v =
    distancePower e u * radius (u 0 - u 1)^(e-2*Δ) *
      radius (v 0 - v 1)^(e-2*Δ) * (‖Channel.ground hg e‖ / (2:ℝ)^e)^2 := by
  have hp : 0 < radius (v 0 - v 1) := radius_pos (sub_ne_zero.mpr fun he =>
    hs.inner.good.1.ne (by decide : (0:Fin 2) ≠ 1) (congrArg ((2:ℝ) • ·) he))
  rw [coefficient,Correlation.price,Correlation.main,coupled_simp hs.outer,coupled_simp hs.inner,
    Pi.smul_apply,Pi.smul_apply,← smul_sub,radius_smul zero_le_two,
    Real.mul_rpow zero_le_two hp.le,Real.rpow_sub zero_lt_two,Reheat.Reconstruction.Moment.weight,
    pow_one,Real.rpow_neg zero_le_two,← outer_eq hs]
  have hp' := Real.rpow_pos_of_pos zero_lt_two e
  have hq' := Real.rpow_pos_of_pos zero_lt_two (2*Δ)
  field_simp

def calibratedPulse (Q : FieldLaw 2) (hg : Dose.Leg.Geometry K Δ) (e : ℝ) (H : Infrared.Dipole) :
    Pulse :=
  { prepared Q hg e H with
    gain := (1/2:ℝ)^e * Bond.Stationary.factor Q ^ 2 / strength hg e H }

theorem value_eq (hg : Dose.Leg.Geometry K Δ) (e : ℝ) (hw : Windows A H) (w : Layout) :
    value hg e A H w = distancePower e w.1 * weight Δ e A w.1 * weight Δ e H w.2 *
      (‖Channel.ground hg e‖ / (2:ℝ)^e)^2 := by
  by_cases hm : mass A H w = 0
  · rw [value,hm,zero_mul]
    rcases mul_eq_zero.mp hm with hh|hh <;> simp only [weight,hh,zero_mul,mul_zero]
  rw [value,coefficient_eq hg (hw.shell w hm),mass,weight,weight]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer
end
