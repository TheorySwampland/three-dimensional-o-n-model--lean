module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Variation.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Same
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Radial.Integral
import Mathlib.Tactic.NormNum

/-! Both physical radii follow the same logarithmic clock. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time

open Real Set MeasureTheory StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection.WingMotion (freeSlope)
open NonGaussian (betaChi)
open Plane (entropy)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {β : ℝ}

def work (S : Finset Sweep.Site → ℝ) (β t : ℝ) :=
  Shoulder.payment S (exp t) (exp t) β

def flux (S : Finset Sweep.Site → ℝ) (β t : ℝ) :=
  π * freeSlope S β t + 2*π * work S β t

theorem force_data (hν : IsFreeBoundaryState betaChi ν) :
    Shoulder.Fillet.UnitForce (entropy ν) (1/16) ∧ Shoulder.Balance (entropy ν) (1/16) ∧
      ∃ F, ForceControl (Shoulder.force (entropy ν)) (1/16) F := by
  obtain ⟨_, _, hc, _, hw⟩ := Prior.rectangle
  exact Variation.physical_force (Plane.box hν) (Plane.strip hν) (Plane.reflection hν)
    (Probe.Straight.Side.exterior hν) hc hw

theorem price_integrable (hν : IsFreeBoundaryState betaChi ν) (hb : β ∈ Ioc 0 (1/16:ℝ))
    (a b : ℝ) : IntervalIntegrable (work (entropy ν) β) volume a b := by
  obtain ⟨_,hg,_,hf⟩ := force_data hν
  unfold work
  simpa only [add_zero] using shift_integrable (Plane.strip hν) hg hb
    (by norm_num) hf a b 0

theorem slope_integrable (hν : IsFreeBoundaryState betaChi ν) (β a b : ℝ) :
    IntervalIntegrable (freeSlope (entropy ν) β) volume a b := by
  simpa only [zero_add] using
    Potential.Slide.interval (Radial.slope_local (Plane.strip hν) β 0) a b

theorem flux_integrable (hν : IsFreeBoundaryState betaChi ν) (hb : β ∈ Ioc 0 (1/16:ℝ))
    (a b : ℝ) : IntervalIntegrable (flux (entropy ν) β) volume a b :=
  ((slope_integrable hν β a b).const_mul π).add
    ((price_integrable hν hb a b).const_mul (2*π))

private theorem plane_le (hν : IsFreeBoundaryState betaChi ν) (hb : β ∈ Ioc 0 (1/16:ℝ))
    {a b : ℝ} (hab : a ≤ b) :
    Radial.mean (entropy ν) β b b - Radial.mean (entropy ν) β a a =
    ∫ v in a..b, flux (entropy ν) β v := by
  obtain ⟨hi,hg,_,hf⟩ := force_data hν
  obtain ⟨_,_,hc,_,hw⟩ := Prior.rectangle
  have he := Probe.Straight.Side.exterior hν
  obtain ⟨_,hd,hh⟩ := Radial.half_bound (Plane.box hν) (Plane.strip hν) he hc hw
  unfold flux
  rw [intervalIntegral.integral_add ((slope_integrable hν β a b).const_mul π)
    ((price_integrable hν hb a b).const_mul (2*π)), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  exact same (Plane.strip hν) hg hb (by norm_num) he hd hh hi hf hab

theorem plane (hν : IsFreeBoundaryState betaChi ν) (hb : β ∈ Ioc 0 (1/16:ℝ))
    (a b : ℝ) :
    Radial.mean (entropy ν) β b b - Radial.mean (entropy ν) β a a =
    ∫ v in a..b, flux (entropy ν) β v := by
  rcases le_total a b with hab | hab
  · exact plane_le hν hb hab
  rw [intervalIntegral.integral_symm, ← plane_le hν hb hab, neg_sub]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time
end
