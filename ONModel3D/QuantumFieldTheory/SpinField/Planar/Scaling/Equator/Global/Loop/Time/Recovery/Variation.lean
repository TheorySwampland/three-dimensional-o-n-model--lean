module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Recovery.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Recovery.Prefix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A single positive discrepancy pays the mean slope, the outer
slope, and the full variation between them. All relative labels
use the same time window before taking any limit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Recovery

open Filter MeasureTheory Set Real StatisticalMechanics
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection.Loop
open NonGaussian (betaChi)
open Plane (entropy)
open Window (aperture lossRate table)

variable {S : Finset Sweep.Site → ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {α p z C D γ q : ℝ} {T t : ℕ → ℝ} {k : ℕ → ℕ}

variable {x a b u H K : ℝ} {j : ℕ}

open Solo (signal cap)


open Probe.Straight
open UniqueCFT.Selection.WingMotion (freeSlope)

theorem mean_integrable (hν : IsFreeBoundaryState betaChi ν) (hp : 0 < p)
    (hx : exp x ≤ 1/16) (a b : ℝ) :
    IntervalIntegrable (meanSlope (entropy ν) p x) volume a b := by
  have hw : IntervalIntegrable (Fixed.motion (entropy ν) p x) volume a b :=
    integral_of_weighted zero_lt_one (Solo.work_weighted hν zero_lt_one hp hx 0) a b
  have hd := integral_of_weighted zero_lt_one (driver_weighted hν zero_lt_one hp hx) a b
  rw [show meanSlope (entropy ν) p x = fun u =>
      π⁻¹ * (driver (entropy ν) p x u - 2*π*Fixed.motion (entropy ν) p x u) by
    funext u
    rw [Fixed.driver_eq hν hp hx,add_sub_cancel_right,inv_mul_cancel_left₀ pi_pos.ne']
    rfl]
  exact (hd.sub (hw.const_mul _)).const_mul _

theorem Calm.variation (h : Calm (entropy ν) α p z γ t)
    (hν : IsFreeBoundaryState betaChi ν) :
    Cost t γ (fun j u => |meanSlope (entropy ν) p (aperture z j) u -
      freeSlope (entropy ν) (exp (aperture z j)) u|) := by
  refine (h.positive hν).mono (.of_forall fun j a b => ?_)
    (.of_forall fun j u => (envelope hν h.power.1 (h.aperture_small j) u).2.1)
  simpa only [Real.norm_eq_abs] using
    ((mean_integrable hν h.power.1 (h.aperture_small j) a b).sub
      (slope_integrable hν (exp (aperture z j)) a b)).norm

theorem Calm.mean (h : Calm (entropy ν) α p z γ t)
    (hν : IsFreeBoundaryState betaChi ν) :
    Cost t γ (fun j u => |meanSlope (entropy ν) p (aperture z j) u - gap (entropy ν) j u|) := by
  refine (h.positive hν).mono (.of_forall fun j a b => ?_)
    (.of_forall fun j u => (envelope hν h.power.1 (h.aperture_small j) u).2.2.2)
  simpa only [Real.norm_eq_abs] using
    ((mean_integrable hν h.power.1 (h.aperture_small j) a b).sub
      (integral_of_weighted h.alpha (gap_weighted hν h.alpha j 0) a b)).norm

theorem Calm.relative_cost (h : Calm (entropy ν) α p z γ t)
    (hν : IsFreeBoundaryState betaChi ν) (a b : ℝ) (hab : a ≤ b) :
    ∃ C ≥ (0:ℝ), ∀ᶠ j in atTop, ∀ᶠ i in atTop, ∀ u ∈ Ioc (0:ℝ) 1,
      u^p * (∫ s in a..b, |freeSlope (entropy ν) (exp (aperture z j)*u) (t i+s) -
        freeSlope (entropy ν) (exp (aperture z j)) (t i+s)|) ≤ C*exp (-γ*j) := by
  have hv := h.variation hν
  obtain ⟨C,hC,hc⟩ := hv.upper a b hab
  refine ⟨C,hC,?_⟩
  filter_upwards [hv.shifted,hc] with j hj hh
  filter_upwards [hh] with i hi u hu
  rw [← intervalIntegral.integral_const_mul]
  apply le_trans _ hi
  refine intervalIntegral.integral_mono_on hab ?_ (hj _ _ _) (fun s _ =>
    (relative hν h.power.1 (h.aperture_small j) hu _).trans (le_abs_self _))
  have hm (β : ℝ) : IntervalIntegrable (fun s =>
      freeSlope (entropy ν) β (t i+s)) volume a b := by
    simpa only [add_sub_cancel_left] using
      (slope_integrable hν β (t i+a) (t i+b)).comp_add_left (t i)
  simpa only [Real.norm_eq_abs] using
    (((hm (exp (aperture z j)*u)).sub (hm (exp (aperture z j)))).norm.const_mul (u^p))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Recovery
