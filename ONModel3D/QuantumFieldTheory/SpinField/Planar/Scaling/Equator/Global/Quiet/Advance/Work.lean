module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Advance.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Budget.Definition
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Mixed.Ratio
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Mixed.Work
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The power-law work pays a dyadic band of actual apertures, at
a single time or over the same time window. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Change

open Filter MeasureTheory Set Real StatisticalMechanics
open NonGaussian (betaChi)
open Plane (entropy)
open Potential.Power (probability)
open Loop Loop.Time

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {p x c κ w T : ℝ}

private theorem band_law {f : ℝ → ℝ}
    (hp : p ∈ Ioc (0:ℝ) (1/384)) (hc : 0 < c)
    (hw : w ∈ Icc (c*exp x) (exp x/32)) (hk : κ ∈ Icc (1:ℝ) 2)
    (hf : Measurable f) (hn : ∀ z ∈ Ioc (0:ℝ) 1, 0 ≤ f z)
    (hi : Integrable f (Potential.Power.law p)) :
    IntervalIntegrable (fun b => f ((κ/exp x)*b)) volume w (2*w) ∧
      dyadic (fun b => f ((κ/exp x)*b)) w ≤ (1/c/p)*(∫ z, f z ∂Potential.Power.law p) := by
  let d := κ/exp x
  have he : 0 < exp x := exp_pos x
  have hw₀ : 0 < w := (mul_pos hc he).trans_le hw.1
  have hd : 0 < d := div_pos (zero_lt_one.trans_le hk.1) he
  have hw₁ : w ≤ 2*w := by linarith only [hw₀]
  have hcw : c ≤ d*w := by
    change c ≤ (κ/exp x)*w
    rw [div_mul_eq_mul_div,le_div_iff₀ he]
    exact hw.1.trans (le_mul_of_one_le_left hw₀.le hk.1)
  have hu : d*(2*w) ≤ 1 := by
    change (κ/exp x)*(2*w) ≤ 1
    rw [div_mul_eq_mul_div,div_le_one he]
    have h := mul_le_mul_of_nonneg_right hk.2 (mul_nonneg zero_le_two hw₀.le)
    linarith only [h,hw.2,he]
  obtain ⟨hf₀,hbound⟩ := Fixed.Mixed.unit hp hf hn hi
  have hfull := hf₀.comp_mul_left (c := d)
  rw [zero_div] at hfull
  have hsub : Ioc w (2*w) ⊆ Ioc (0:ℝ) (1/d) :=
    Ioc_subset_Ioc hw₀.le ((le_div_iff₀ hd).mpr (by rwa [mul_comm]))
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hw₁).mpr
    (((intervalIntegrable_iff_integrableOn_Ioc_of_le (div_pos one_pos hd).le).mp hfull).mono_set hsub),?_⟩
  have hcoef : d⁻¹/w ≤ 1/c := by
    rw [← one_div d,div_div]
    exact one_div_le_one_div_of_le hc hcw
  have hunit_nonneg : 0 ≤ ∫ z in (0:ℝ)..1, f z := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_nonneg measurableSet_Ioc hn
  have hsegment := intervalIntegral.integral_mono_interval (mul_nonneg hd.le hw₀.le)
    (mul_le_mul_of_nonneg_left hw₁ hd.le) hu
    ((ae_restrict_mem measurableSet_Ioc).mono hn) hf₀
  change dyadic (fun b => f (d*b)) w ≤ _
  rw [dyadic,intervalIntegral.integral_comp_mul_left f hd.ne',smul_eq_mul]
  calc
    _ = (d⁻¹/w)*(∫ z in d*w..d*(2*w), f z) := by ring
    _ ≤ (d⁻¹/w)*((∫ z, f z ∂Potential.Power.law p)/p) :=
      mul_le_mul_of_nonneg_left (hsegment.trans hbound) (div_nonneg (inv_nonneg.mpr hd.le) hw₀.le)
    _ ≤ (1/c)*((∫ z, f z ∂Potential.Power.law p)/p) :=
      mul_le_mul_of_nonneg_right hcoef (hunit_nonneg.trans hbound)
    _ = _ := by ring

private theorem aperture_mul (x κ b : ℝ) : exp x*((κ/exp x)*b) = κ*b := by
  field_simp [(exp_pos x).ne']

theorem work (hν : IsFreeBoundaryState betaChi ν)
    (hp : p ∈ Ioc (0:ℝ) (1/384)) (hx : exp x ≤ 1/16) (hc : 0 < c)
    (hw : w ∈ Icc (c*exp x) (exp x/32)) (hk : κ ∈ Icc (1:ℝ) 2) (t : ℝ) :
    IntervalIntegrable (fun b => Time.work (entropy ν) (κ*b) t) volume w (2*w) ∧
      dyadic (fun b => Time.work (entropy ν) (κ*b) t) w ≤
        (1/c/p)*Fixed.motion (entropy ν) p x t := by
  let f (z : ℝ) := Time.work (entropy ν) (exp x*z) t
  have hf : Measurable f :=
    (measurable_work hν).comp ((measurable_id.const_mul (exp x)).prodMk measurable_const)
  have hn : ∀ z ∈ Ioc (0:ℝ) 1, 0 ≤ f z :=
    fun _ hz => Fixed.Mixed.work_pos hν (time_aperture hx hz) t
  have h := band_law hp hc hw hk hf hn (Solo.work_integrable hν hp.1 hx t)
  simpa only [f,aperture_mul,Fixed.motion,Time.mix] using h

theorem window (hν : IsFreeBoundaryState betaChi ν)
    (hp : p ∈ Ioc (0:ℝ) (1/384)) (hx : exp x ≤ 1/16) (hc : 0 < c)
    (hw : w ∈ Icc (c*exp x) (exp x/32)) (hk : κ ∈ Icc (1:ℝ) 2) (hT : 0 < T) (s : ℝ) :
    IntervalIntegrable (fun b => ∫ u in (0:ℝ)..T, Time.work (entropy ν) (κ*b) (s+u))
      volume w (2*w) ∧
      dyadic (fun b => ∫ u in (0:ℝ)..T, Time.work (entropy ν) (κ*b) (s+u)) w ≤
        (1/c/p)*(∫ u in (0:ℝ)..T, Fixed.motion (entropy ν) p x (s+u)) := by
  let _ := probability hp.1
  let f := Fixed.Mixed.bill (entropy ν) x s (s+T)
  have hst : s ≤ s+T := le_add_of_nonneg_right hT.le
  have hj := Fixed.Mixed.joint hν hp.1 hx hst
  have hf : Integrable f (Potential.Power.law p) := by
    unfold f Fixed.Mixed.bill
    simp only [intervalIntegral.integral_of_le hst]
    exact hj.integral_prod_right
  have hswap : (∫ z, f z ∂Potential.Power.law p) =
      ∫ u in (0:ℝ)..T, Fixed.motion (entropy ν) p x (s+u) := by
    rw [intervalIntegral.integral_comp_add_left,add_zero]
    simp only [f,Fixed.Mixed.bill,intervalIntegral.integral_of_le hst]
    exact (integral_integral_swap
      (f := fun t z => Time.work (entropy ν) (exp x*z) t) hj).symm
  have heq (b : ℝ) : f ((κ/exp x)*b) =
      ∫ u in (0:ℝ)..T, Time.work (entropy ν) (κ*b) (s+u) := by
    change Fixed.Mixed.bill (entropy ν) x s (s+T) ((κ/exp x)*b) = _
    rw [intervalIntegral.integral_comp_add_left,add_zero,Fixed.Mixed.bill,aperture_mul]
  have h := band_law (f := f) hp hc hw hk (Fixed.Mixed.bill_measurable hν x hst)
    (Fixed.Mixed.bill_pos hν hx hst) hf
  simpa only [hswap,heq] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Change
