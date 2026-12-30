module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Bound.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Plane
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Radial.Integral
import Mathlib.Tactic.NormNum

/-! At each temperature, simultaneous motion of both radii integrates the angular flux. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift

open Equator Equator.Loop Equator.Loop.Time
open Real Set MeasureTheory StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection.WingMotion (freeSlope)

variable {β : ℝ}

theorem force_data (hI : Input) (τ : Length.Band) :
    Shoulder.Fillet.UnitForce (Surface.entropy τ) (1/16) ∧ Shoulder.Balance (Surface.entropy τ) (1/16) ∧
      ∃ F, ForceControl (Shoulder.force (Surface.entropy τ)) (1/16) F := by
  obtain ⟨_, _, hc, _, hw⟩ := hI.panel τ
  exact Variation.physical_force (Surface.partition τ) (Surface.strip τ) (Surface.entropy_reflection τ)
    (Surface.Rim.exterior τ) hc hw

theorem price_integrable (hI : Input) (τ : Length.Band) (hb : β ∈ Ioc 0 (1/16:ℝ))
    (a b : ℝ) : IntervalIntegrable (work (Surface.entropy τ) β) volume a b := by
  obtain ⟨_,hg,_,hf⟩ := force_data hI τ
  unfold work
  simpa only [add_zero] using shift_integrable (Surface.strip τ) hg hb
    (by norm_num) hf a b 0

theorem slope_integrable (_hI : Input) (τ : Length.Band) (β a b : ℝ) :
    IntervalIntegrable (freeSlope (Surface.entropy τ) β) volume a b := by
  simpa only [zero_add] using
    Potential.Slide.interval (Radial.slope_local (Surface.strip τ) β 0) a b

theorem flux_integrable (hI : Input) (τ : Length.Band) (hb : β ∈ Ioc 0 (1/16:ℝ))
    (a b : ℝ) : IntervalIntegrable (flux (Surface.entropy τ) β) volume a b :=
  ((slope_integrable hI τ β a b).const_mul π).add
    ((price_integrable hI τ hb a b).const_mul (2*π))

private theorem plane_le (hI : Input) (τ : Length.Band) (hb : β ∈ Ioc 0 (1/16:ℝ))
    {a b : ℝ} (hab : a ≤ b) :
    Radial.mean (Surface.entropy τ) β b b - Radial.mean (Surface.entropy τ) β a a =
    ∫ v in a..b, flux (Surface.entropy τ) β v := by
  obtain ⟨hi,hg,_,hf⟩ := force_data hI τ
  obtain ⟨_,_,hc,_,hw⟩ := hI.panel τ
  have he := Surface.Rim.exterior τ
  obtain ⟨_,hd,hh⟩ := Radial.half_bound (Surface.partition τ) (Surface.strip τ) he hc hw
  unfold flux
  rw [intervalIntegral.integral_add ((slope_integrable hI τ β a b).const_mul π)
    ((price_integrable hI τ hb a b).const_mul (2*π)), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  exact same (Surface.strip τ) hg hb (by norm_num) he hd hh hi hf hab

theorem plane (hI : Input) (τ : Length.Band) (hb : β ∈ Ioc 0 (1/16:ℝ))
    (a b : ℝ) :
    Radial.mean (Surface.entropy τ) β b b - Radial.mean (Surface.entropy τ) β a a =
    ∫ v in a..b, flux (Surface.entropy τ) β v := by
  rcases le_total a b with hab | hab
  · exact plane_le hI τ hb hab
  rw [intervalIntegral.integral_symm, ← plane_le hI τ hb hab, neg_sub]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift
end
