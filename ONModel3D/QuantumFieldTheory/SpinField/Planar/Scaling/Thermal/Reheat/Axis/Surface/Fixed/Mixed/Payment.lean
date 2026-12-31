module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Mixed.Anchor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Fixed.Mixed.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Driver
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Bound.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Mixed.Payment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Fixed.Budget.Slope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Fixed.Mixed.Quantile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Rim.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Bound.Measurable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Solo.Work
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Mixed.Anchor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Mixed.Payment
import Mathlib.Tactic.Ring

/-! Translate the local endpoint reading to the initial profile and
pay for the difference by the work in the same time interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Fixed.Mixed

open Equator Equator.Loop Equator.Loop.Time Equator.Loop.Time.Fixed
open Equator.Loop.Time.Fixed.Mixed

open Filter MeasureTheory Real Set StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection UniqueCFT.Selection.Loop
open UniqueCFT.Selection.WingMotion (freeSlope)

variable {p x b t u : ℝ}

variable {s R : ℝ}

theorem change (hIn : Surface.Drift.Input) (τ : Length.Band) (hp : 0 < p)
    (hx : exp x ≤ 1/16) (hst : s ≤ t) (htu : t ≤ u) (hur : u ≤ s+R) :
    |Equator.Loop.Time.profile (Surface.entropy τ) p (t,x) - Equator.Loop.Time.profile (Surface.entropy τ) p (s,x)| +
      (∫ v in t..u, budget (Surface.entropy τ) p x v) ≤
        ∫ v in 0..R, budget (Surface.entropy τ) p x (s+v) := by
  have hi := budget_integrable hIn τ hp hx s t
  have hj := budget_integrable hIn τ hp hx t u
  have hd := local_integral (Surface.Drift.driver_weighted hIn τ zero_lt_one hp hx) s t
  have hh : IntervalIntegrable (fun z => |driver (Surface.entropy τ) p x z|) volume s t := by
    simpa only [Real.norm_eq_abs] using hd.norm
  rw [intervalIntegral.integral_comp_add_left,add_zero,Surface.Drift.driver_increment hIn τ hp hx s t]
  refine le_trans ?_ (intervalIntegral.integral_mono_interval le_rfl (hst.trans htu) hur
    (.of_forall fun z => zero_le_one.trans (budget_one hIn τ hp hx z))
    (budget_integrable hIn τ hp hx _ _))
  rw [← intervalIntegral.integral_add_adjacent_intervals hi hj]
  exact add_le_add ((intervalIntegral.abs_integral_le_integral_abs hst).trans
    (intervalIntegral.integral_mono_on hst hh hi (fun z _ => driver_le hIn τ hp hx z))) le_rfl

theorem anchored (hIn : Surface.Drift.Input) (τ : Length.Band) (hp : p ∈ Ioc (0:ℝ) (1/384))
    (hx : exp x ≤ 1/16) (hst : s ≤ t) (htu : t ≤ u) (hur : u ≤ s+R) :
    (∫ z in Icc (1/32:ℝ) (1/16), |Radial.endpoint (Surface.entropy τ) (exp x*z) t u -
      Equator.Loop.Time.profile (Surface.entropy τ) p (s,x)|) ≤ 3*Equator.Loop.Time.Fixed.Mixed.price p * budget (Surface.entropy τ) p x t +
        (3*Equator.Loop.Time.Fixed.Mixed.price p+3*Equator.Loop.Time.Fixed.Mixed.price p/p+1) * ∫ v in 0..R, budget (Surface.entropy τ) p x (s+v) := by
  have hi := endpoint_integrable hIn τ hp hx htu
  have hj := shifted_integrable hIn τ hp hx htu s
  have hh : IntegrableOn (fun _ : ℝ =>
      |Equator.Loop.Time.profile (Surface.entropy τ) p (t,x) - Equator.Loop.Time.profile (Surface.entropy τ) p (s,x)|) (Icc (1/32:ℝ) (1/16)) :=
    integrable_const _
  have he := setIntegral_mono_on hj (hi.add hh) measurableSet_Icc (fun _ _ => abs_sub_le _ _ _)
  simp only [Pi.add_apply] at he
  rw [integral_add hi hh,width] at he
  have hc : 0 ≤ 3*Equator.Loop.Time.Fixed.Mixed.price p := mul_nonneg (by norm_num) (price_pos hp.1).le
  exact (he.trans (add_le_add (average hIn τ hp hx htu) le_rfl)).trans
    (widen (add_nonneg hc (div_nonneg hc hp.1.le))
      (intervalIntegral.integral_nonneg htu fun r _ => zero_le_one.trans (budget_one hIn τ hp.1 hx r))
      (abs_nonneg _) (change hIn τ hp.1 hx hst htu hur))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Fixed.Mixed
end


noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Fixed.Mixed

open Equator Equator.Loop Equator.Loop.Time Equator.Loop.Time.Fixed
open Equator.Loop.Time.Fixed.Mixed

open Real Set MeasureTheory StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Shoulder (left point rise)

variable {p x a t u : ℝ}

theorem payment (hIn : Surface.Drift.Input) (τ : Length.Band) (hp : p ∈ Ioc (0:ℝ) (1/384))
    (hx : exp x ≤ 1/16) (ha : a ∈ Ioc (0:ℝ) (exp x/64)) (htu : t ≤ u) :
    let S := Surface.entropy τ
    let f := fun z => |inner S (exp t) (exp u) (exp x*z) a -
      single S (exp t) (exp x*z) a - exp t * Shoulder.force S (exp t) (exp u) (exp x*z)|
    IntegrableOn f (Icc (1/32:ℝ) (1/16)) ∧
      (∫ z in Icc (1/32:ℝ) (1/16), f z) ≤ (1/tan (a/2)/p)*budget S p x t := by
  intro S f
  let J := Icc (1/32:ℝ) (1/16)
  let W := fun z => work S (exp x*z) t
  have hm : Measurable W :=
    (Surface.Drift.measurable_work hIn τ).comp ((measurable_id.const_mul _).prodMk measurable_const)
  have hn (z : ℝ) (hz : z ∈ Ioc (0:ℝ) 1) : 0 ≤ W z :=
    work_pos hIn τ (time_aperture hx hz) t
  obtain ⟨hi,hW⟩ := ratio hp hm hn (Surface.Drift.Solo.work_integrable hIn τ hp.1 hx t)
    (show (1:ℝ) ∈ Icc 1 2 by norm_num)
  simp only [one_mul] at hi hW
  change (∫ z in J, W z) ≤ motion S p x t/p at hW
  have hB : motion S p x t ≤ budget S p x t :=
    (le_add_of_nonneg_left (retained_nonneg hIn τ p t)).trans
      ((le_add_of_nonneg_right (Surface.Drift.profile_order hIn τ hp.1 hx t)).trans (action_le hIn τ hp.1 hx t))
  have ht : 0 < tan (a/2) := Shoulder.Fillet.tan_half_pos
    ⟨ha.1,by linarith only [ha.2,hx]⟩
  have hk : 0 ≤ 1/tan (a/2) := (div_pos zero_lt_one ht).le
  obtain ⟨_,_,hc,_,hw⟩ := hIn.panel τ
  have hbalance := Radial.balance (Surface.partition τ) (Surface.strip τ)
    (Surface.Rim.exterior τ) hc hw
  have hle (z : ℝ) (hz : z ∈ J) : f z ≤ (1/tan (a/2))*W z := by
    have hsmall : z ∈ Ioc (0:ℝ) 1 := ⟨(by norm_num : (0:ℝ) < 1/32).trans_le hz.1,
      hz.2.trans (by norm_num)⟩
    have hab : a ≤ exp x*z := calc
      _ ≤ exp x/64 := ha.2
      _ = exp x*(1/64) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hz.1]) (exp_pos x).le
    have hb := time_aperture hx hsmall
    have htail := inner_tail (Surface.strip τ) hbalance (exp_pos t) (exp_le_exp.mpr htu) ha.1 hab hb.2
    change f z ≤ (exp x*z/tan (a/2))*W z at htail
    exact htail.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (hb.2.trans (by norm_num)) ht.le) (hn z hsmall))
  have hf : Measurable f :=
    (measurable_tail S (exp t) (exp u) a ha.1.le).comp (measurable_id.const_mul _)
  have hi' : IntegrableOn (fun z => (1/tan (a/2))*W z) J := hi.const_mul _
  have hj : IntegrableOn f J := by
    refine hi'.mono' hf.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) (show MeasurableSet J from measurableSet_Icc)] with z hz
    rw [Real.norm_of_nonneg (show 0 ≤ f z from abs_nonneg _)]
    exact hle z hz
  refine ⟨hj,?_⟩
  calc
    (∫ z in J, f z) ≤ ∫ z in J, (1/tan (a/2))*W z :=
      setIntegral_mono_on hj hi' measurableSet_Icc hle
    _ ≤ (1/tan (a/2))*(budget S p x t/p) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hW.trans (div_le_div_of_nonneg_right hB hp.1.le)) hk
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Fixed.Mixed
end
