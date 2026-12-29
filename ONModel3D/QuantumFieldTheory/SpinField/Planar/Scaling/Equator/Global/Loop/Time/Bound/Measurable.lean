module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Plane
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Integral
import UniqueCFT.Entropy.Loop.ForceWork
import UniqueCFT.Selection.PotentialFillet

/-! # Joint measurability in the opening and logarithmic time

For the free slope, the reference region, the rooted observation and
the endpoint of the angular integral all vary with the two parameters. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time

open MeasureTheory Real StatisticalMechanics Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Sweep.Shoulder
open UniqueCFT.Selection.WingMotion (tangentFactor freeSlope)
open NonGaussian (betaChi)
open Plane (entropy)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

private theorem measurable_deficit {S : Finset Sweep.Site → ℝ} {M : ℝ}
    (hs : StripEntropy S M) :
    Measurable (fun q : ℝ × ℝ => deficit S (exp q.2) q.1) := by
  let F (q : ℝ × ℝ) (φ : ℝ) := filletWeight q.1 φ * isolated S (exp q.2) q.1 φ
  have hr : Measurable (fun p : (ℝ × ℝ) × ℝ => exp p.1.2) :=
    measurable_exp.comp measurable_fst.snd
  have hi : Measurable (fun p : (ℝ × ℝ) × ℝ => isolated S (exp p.1.2) p.1.1 p.2) :=
    ((rootMean_antitone hs.submod hs.site).measurable.comp hr).sub
      (TwoSided.measurable_pressure S (measurable_left hr measurable_fst.fst)
        (measurable_point hr measurable_fst.fst (measurable_rise hr measurable_snd)).neg)
  have hw : Measurable (fun p : (ℝ × ℝ) × ℝ => filletWeight p.1.1 p.2) := by
    simp only [filletWeight, tan_eq_sin_div_cos]
    fun_prop
  have hf : Measurable (fun p : (ℝ × ℝ) × ℝ =>
      (Ioc 0 p.1.1).indicator (F p.1) p.2) :=
    (hw.mul hi).indicator ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst.fst))
  have hm : Measurable (fun q : ℝ × ℝ => ∫ φ in Ioc 0 q.1, F q φ) := by
    simp_rw [← integral_indicator measurableSet_Ioc]
    exact hf.stronglyMeasurable.integral_prod_right.measurable
  exact (((measurable_exp.comp measurable_snd).pow_const 2).const_mul (2:ℝ)).mul hm

theorem measurable_slope (hν : IsFreeBoundaryState betaChi ν) :
    Measurable (fun q : ℝ × ℝ => freeSlope (entropy ν) q.1 q.2) := by
  have hs := Plane.strip hν
  have hw : Measurable tangentFactor := by
    change Measurable (fun β : ℝ => 2 * tan (β/2) / β)
    simp only [tan_eq_sin_div_cos]
    fun_prop
  have hp : Measurable (pairLog (entropy ν)) := (Probe.Straight.reading_continuous hs).measurable
  have ht : Measurable (straightLog (entropy ν)) := (Probe.Straight.ceiling_continuous hs).measurable
  exact ((hw.comp measurable_fst).mul ((ht.sub hp).comp measurable_snd)).sub
    ((measurable_deficit hs).div measurable_fst)

theorem measurable_work (_hν : IsFreeBoundaryState betaChi ν) :
    Measurable (fun q : ℝ × ℝ => work (entropy ν) q.1 q.2) :=
  measurable_payment _ (measurable_exp.comp measurable_snd)
    (measurable_exp.comp measurable_snd) measurable_fst

theorem measurable_flux (hν : IsFreeBoundaryState betaChi ν) :
    Measurable (fun q : ℝ × ℝ => flux (entropy ν) q.1 q.2) :=
  ((measurable_slope hν).const_mul π).add ((measurable_work hν).const_mul (2*π))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time
end
