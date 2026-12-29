module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Integral
public import UniqueCFT.Selection.PotentialFillet
import UniqueCFT.Entropy.Loop.ForceWork

/-! Local integrability of the measured free slope. In a bounded
time window the pressure difference is bounded by the two site
charges, including along the moving circular wing. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Radial

open Filter MeasureTheory Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Window.Pulse

open Shoulder UniqueCFT.Selection.WingMotion
open Probe.Straight

variable {S : Finset Sweep.Site → ℝ} {M : ℝ}

theorem deficit_integrable (hs : StripEntropy S M) (u t : ℝ) (k : ℕ) :
    IntegrableOn (fun r => deficit S (exp (t+r)) u) (Potential.band k) := by
  let f (q : ℝ × ℝ) := exp (t+q.1)
  let g (q : ℝ × ℝ) := filletWeight u q.2 * isolated S (f q) u q.2
  have hr : Measurable f := measurable_exp.comp (measurable_const.add measurable_fst)
  have hw : Continuous (filletWeight u) := by unfold filletWeight; fun_prop
  have hg : Measurable g :=
    (hw.measurable.comp measurable_snd).mul
      (((rootMean_antitone hs.submod hs.site).measurable.comp hr).sub
        (TwoSided.measurable_pressure S (measurable_left hr measurable_const)
          (measurable_point hr measurable_const (measurable_rise hr measurable_snd)).neg))
  let μ : Measure ℝ := volume.restrict (Potential.band k)
  let ν : Measure ℝ := volume.restrict (Ioc 0 u)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have hw' : Integrable (filletWeight u) ν :=
    (hw.integrableOn_Icc (a := 0) (b := u) (μ := volume)).mono_set Ioc_subset_Icc_self
  have hi : Integrable g (μ.prod ν) := by
    refine ((hw'.comp_snd μ).norm.mul_const (M + M)).mono' hg.aestronglyMeasurable ?_
    filter_upwards with q
    unfold g
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (by
      rw [Real.norm_eq_abs, isolated]
      exact (abs_sub _ _).trans (add_le_add (rootMean_abs_le hs.site _)
        (TwoSided.pressure_bound hs.site _ _))) (norm_nonneg _)
  have hj : IntegrableOn (fun r => ∫ θ, g (r,θ) ∂ν) (Potential.band k) :=
    hi.integral_prod_left
  have hc : Continuous (fun r : ℝ => 2 * exp (t+r)^2) := by fun_prop
  exact hj.continuousOn_mul hc.continuousOn isCompact_Icc

theorem slope_local (hs : StripEntropy S M) (u t : ℝ) (k : ℕ) :
    IntegrableOn (fun r => freeSlope S u (t+r)) (Potential.band k) := by
  have hi : IntegrableOn (fun r => straightLog S (t+r)) (Potential.band k) :=
    ((ceiling_continuous hs).comp
      (continuous_const.add continuous_id)).continuousOn.integrableOn_compact isCompact_Icc
  exact ((hi.sub (reading_integrable hs t k)).const_mul (tangentFactor u)).sub
    ((deficit_integrable hs u t k).div_const u)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Radial
