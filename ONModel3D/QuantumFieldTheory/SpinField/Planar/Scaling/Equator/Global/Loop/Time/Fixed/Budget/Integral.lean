module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Budget.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-! Local integrability at a fixed aperture. The unbounded-time
estimate for the isolated error is not needed here. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed

open MeasureTheory Real Filter Set
open UniqueCFT.Selection UniqueCFT.Selection.Loop
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open scoped Topology

open StatisticalMechanics
open NonGaussian (betaChi)
open Plane (entropy)
open Solo (signal q)
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {α p x : ℝ}

theorem local_integral {Y : ℝ → ℝ} (h : Weighted 1 Y 0) (a b : ℝ) :
    IntervalIntegrable Y volume a b := by
  have hn (z : ℝ) : timeKernel 1 z ≠ 0 := by unfold timeKernel; positivity
  have hc : Continuous (fun z => (timeKernel 1 z)⁻¹) :=
    (show Continuous (timeKernel 1) from by unfold timeKernel; fun_prop).inv₀ hn
  have hi : Integrable (fun z => timeKernel 1 z * Y z) := by
    simpa only [Weighted,zero_add] using h
  have hj := (hi.intervalIntegrable (a := a) (b := b)).continuousOn_mul hc.continuousOn
  simpa only [inv_mul_cancel_left₀ (hn _)] using hj

theorem reserve_measurable (hν : IsFreeBoundaryState betaChi ν) (x : ℝ) :
    Measurable (reserve (entropy ν) x) := by
  have hm : Measurable (pairLog (entropy ν)) :=
    (Probe.Straight.reading_continuous (Plane.strip hν)).measurable
  exact hm.add (Solo.measurable_soloError (Plane.strip hν) measurable_exp measurable_const)

theorem reserve_integrable (hν : IsFreeBoundaryState betaChi ν)
    (hx : exp x ≤ 1/16) (a b : ℝ) :
    IntervalIntegrable (reserve (entropy ν) x) volume a b := by
  have hh := local_integral (Solo.strip_weighted hν zero_lt_one 0) a b
  have he : IntervalIntegrable (Solo.error (entropy ν) (exp x)) volume a b := by
    let B := 8*(|entropy ν {0}|+1)
    have hu : Continuous (fun u : ℝ => B*(exp u)^2) := by fun_prop
    have hm : Measurable (Solo.error (entropy ν) (exp x)) :=
      Solo.measurable_soloError (Plane.strip hν) measurable_exp measurable_const
    rw [intervalIntegrable_iff]
    refine ((intervalIntegrable_iff.mp (hu.intervalIntegrable a b))).mono'
      hm.aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_eq_abs]
    exact Solo.abs_soloError (Plane.strip hν) (exp z) (by linarith only [hx])
  exact hh.add he

theorem budget_measurable (hν : IsFreeBoundaryState betaChi ν) (hp : 0 < p) (x : ℝ) :
    Measurable (budget (entropy ν) p x) :=
  ((measurable_const.add (action_measurable hν hp x)).add (reserve_measurable hν x)).add
    (continuous_abs.measurable.comp (driver_measurable hν hp x))

theorem budget_integrable (hν : IsFreeBoundaryState betaChi ν) (hp : 0 < p)
    (hx : exp x ≤ 1/16) (a b : ℝ) :
    IntervalIntegrable (budget (entropy ν) p x) volume a b := by
  have hi := local_integral (action_weighted hν zero_lt_one hp hx 0) a b
  have hd := local_integral (driver_weighted hν zero_lt_one hp hx) a b
  have hu : IntervalIntegrable (fun u => |driver (entropy ν) p x u|) volume a b := by
    simpa only [Real.norm_eq_abs] using hd.norm
  exact ((intervalIntegrable_const.add hi).add (reserve_integrable hν hx a b)).add hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed
end
