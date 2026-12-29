module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Mixed.Average
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Return the unequal-radius sample to the common base time of the
labels. All changes to the two clocks use a single translated interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Mixed

open Filter MeasureTheory Real Set StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection UniqueCFT.Selection.Loop
open UniqueCFT.Selection.WingMotion (freeSlope)
open NonGaussian (betaChi)
open Plane (entropy)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {p x b t u : ℝ}

variable {s R : ℝ}

theorem change (hν : IsFreeBoundaryState betaChi ν) (hp : 0 < p)
    (hx : exp x ≤ 1/16) (hst : s ≤ t) (htu : t ≤ u) (hur : u ≤ s+R) :
    |profile (entropy ν) p (t,x) - profile (entropy ν) p (s,x)| +
      (∫ v in t..u, budget (entropy ν) p x v) ≤
        ∫ v in 0..R, budget (entropy ν) p x (s+v) := by
  have hi := budget_integrable hν hp hx s t
  have hj := budget_integrable hν hp hx t u
  have hd := local_integral (driver_weighted hν zero_lt_one hp hx) s t
  have hh : IntervalIntegrable (fun z => |driver (entropy ν) p x z|) volume s t := by
    simpa only [Real.norm_eq_abs] using hd.norm
  rw [intervalIntegral.integral_comp_add_left,add_zero,driver_increment hν hp hx s t]
  refine le_trans ?_ (intervalIntegral.integral_mono_interval le_rfl (hst.trans htu) hur
    (.of_forall fun z => zero_le_one.trans (budget_one hν hp hx z))
    (budget_integrable hν hp hx _ _))
  rw [← intervalIntegral.integral_add_adjacent_intervals hi hj]
  exact add_le_add ((intervalIntegral.abs_integral_le_integral_abs hst).trans
    (intervalIntegral.integral_mono_on hst hh hi (fun z _ => driver_le hν hp hx z))) le_rfl

private theorem widen {B J D W K : ℝ} (hk : 0 ≤ K) (hj : 0 ≤ J) (hd : 0 ≤ D)
    (hw : D+J ≤ W) : B+K*J+1/32*D ≤ B+(K+1)*W := by
  linarith only [hj,hd,hw,mul_le_mul_of_nonneg_left hw hk,mul_nonneg hk hd]

theorem anchored (hν : IsFreeBoundaryState betaChi ν) (hp : p ∈ Ioc (0:ℝ) (1/384))
    (hx : exp x ≤ 1/16) (hst : s ≤ t) (htu : t ≤ u) (hur : u ≤ s+R) :
    (∫ z in Icc (1/32:ℝ) (1/16), |Radial.endpoint (entropy ν) (exp x*z) t u -
      profile (entropy ν) p (s,x)|) ≤ 3*price p * budget (entropy ν) p x t +
        (3*price p+3*price p/p+1) * ∫ v in 0..R, budget (entropy ν) p x (s+v) := by
  have hi := endpoint_integrable hν hp hx htu
  have hj := shifted_integrable hν hp hx htu s
  have hh : IntegrableOn (fun _ : ℝ =>
      |profile (entropy ν) p (t,x) - profile (entropy ν) p (s,x)|) (Icc (1/32:ℝ) (1/16)) :=
    integrable_const _
  have he := setIntegral_mono_on hj (hi.add hh) measurableSet_Icc (fun _ _ => abs_sub_le _ _ _)
  simp only [Pi.add_apply] at he
  rw [integral_add hi hh,width] at he
  have hc : 0 ≤ 3*price p := mul_nonneg (by norm_num) (price_pos hp.1).le
  exact (he.trans (add_le_add (average hν hp hx htu) le_rfl)).trans
    (widen (add_nonneg hc (div_nonneg hc hp.1.le))
      (intervalIntegral.integral_nonneg htu fun r _ => zero_le_one.trans (budget_one hν hp.1 hx r))
      (abs_nonneg _) (change hν hp.1 hx hst htu hur))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Mixed
end
