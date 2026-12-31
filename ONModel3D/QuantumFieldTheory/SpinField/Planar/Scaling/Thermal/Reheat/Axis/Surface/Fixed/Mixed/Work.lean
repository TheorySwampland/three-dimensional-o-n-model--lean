module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Mixed.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Fixed.Mixed.Quantile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Fixed.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Mixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Mixed.Work
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Bound.Measurable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Solo.Work
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Driver
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Mixed.Mean
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Real.Pi.Bounds
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Mixed
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Mixed.Work
import Mathlib.MeasureTheory.Integral.Prod

/-! Averaging the mixed increment and the radial work in the aperture
variable gives a common bound for the endpoint readings. -/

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

private theorem free (hIn : Surface.Drift.Input) (τ : Length.Band) (hp : p ∈ Ioc (0:ℝ) (1/384))
    (hx : exp x ≤ 1/16) (hb : b ∈ Icc (exp x/32) (exp x/8)) (s : ℝ) :
    |freeSlope (Surface.entropy τ) b s| ≤ 256 * budget (Surface.entropy τ) p x s := by
  have hh := band hb
  have ht : 1/32 ≤ b/exp x := (le_div_iff₀ (exp_pos _)).mpr (by
    rw [one_div,inv_mul_eq_div]; exact hb.1)
  have hi := div_nonneg hh.1.le (exp_pos x).le
  have hj := (div_le_one (exp_pos _)).mpr hh.2
  have hv : b/exp x ≤ (b/exp x)^p := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_ge (div_pos hh.1 (exp_pos _)) hj
      (show p ≤ 1 by linarith only [hp.2])
  have hw : (b/exp x)^(-p) ≤ 32 := by
    rw [rpow_neg hi,inv_le_comm₀ (rpow_pos_of_pos (div_pos hh.1 (exp_pos _)) p)
      (by norm_num),← one_div]
    exact ht.trans hv
  exact (slope_bound hIn τ hp.1 hx hh s).trans (mul_le_mul_of_nonneg_right
    (by linarith only [hw]) (zero_le_one.trans (budget_one hIn τ hp.1 hx s)))

theorem mean (hIn : Surface.Drift.Input) (τ : Length.Band) (hp : p ∈ Ioc (0:ℝ) (1/384))
    (hx : exp x ≤ 1/16) (hb : b ∈ Icc (exp x/32) (exp x/8)) (htu : t ≤ u) :
    |Radial.mean (Surface.entropy τ) b t u - Equator.Loop.Time.profile (Surface.entropy τ) p (t,x)| ≤
      Equator.Loop.Time.Fixed.Mixed.price p * budget (Surface.entropy τ) p x t +
        Equator.Loop.Time.Fixed.Mixed.price p * ∫ s in t..u, (budget (Surface.entropy τ) p x s + work (Surface.entropy τ) b s) := by
  have hi : IntervalIntegrable (fun s => |freeSlope (Surface.entropy τ) b s|) volume t u := by
    simpa only [Real.norm_eq_abs] using (Surface.Drift.slope_integrable hIn τ b t u).norm
  have hw := Surface.Drift.price_integrable hIn τ (valid hx hb) t u
  have hy := budget_integrable hIn τ hp.1 hx t u
  refine (abs_sub_le _ (Radial.mean (Surface.entropy τ) b t t) _).trans ?_
  rw [add_comm]
  refine add_le_add (quantile hIn τ hp hx hb t) ((square hIn τ (valid hx hb) htu).trans ?_)
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hi.const_mul _) (hw.const_mul _),
    ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on htu ((hi.const_mul _).add (hw.const_mul _))
    ((hy.add hw).const_mul _) (fun s _ => price_rate (free hIn τ hp hx hb s)
      (zero_le_one.trans (budget_one hIn τ hp.1 hx s)) (work_pos hIn τ (valid hx hb) s) hp.1)


theorem endpoint (hIn : Surface.Drift.Input) (τ : Length.Band) (hp : p ∈ Ioc (0:ℝ) (1/384))
    (hx : exp x ≤ 1/16) (hb : b ∈ Icc (exp x/32) (exp x/16)) (htu : t ≤ u) :
    |Radial.endpoint (Surface.entropy τ) b t u - Equator.Loop.Time.profile (Surface.entropy τ) p (t,x)| ≤
      3 * Equator.Loop.Time.Fixed.Mixed.price p * budget (Surface.entropy τ) p x t +
      3 * Equator.Loop.Time.Fixed.Mixed.price p * (∫ s in t..u, budget (Surface.entropy τ) p x s) +
      Equator.Loop.Time.Fixed.Mixed.price p * ∫ s in t..u, (2 * work (Surface.entropy τ) (2*b) s + work (Surface.entropy τ) b s) := by
  have hs := Radial.sector (Surface.strip τ) (Surface.Drift.force_data hIn τ).2.1
  obtain ⟨h₁,h₂⟩ := twice hb
  have hy := budget_integrable hIn τ hp.1 hx t u
  have hi := Surface.Drift.price_integrable hIn τ (valid hx h₁) t u
  have hj := Surface.Drift.price_integrable hIn τ (valid hx h₂) t u
  have ha := mean hIn τ hp hx h₁ htu
  have hc := mean hIn τ hp hx h₂ htu
  have h := enclose (hs.lower (valid hx h₁) t u)
    (hs.upper (valid hx h₁).1 (valid hx h₂).2 t u) ha hc ((abs_nonneg _).trans hc)
  rw [intervalIntegral.integral_add hy hi,intervalIntegral.integral_add hy hj] at h
  rw [intervalIntegral.integral_add (hj.const_mul 2) hi,intervalIntegral.integral_const_mul]
  linarith only [h]


open Potential.Power (support probability)

theorem bill_pos (hIn : Surface.Drift.Input) (τ : Length.Band) (hx : exp x ≤ 1/16)
    (htu : t ≤ u) (z : ℝ) (hz : z ∈ Ioc (0:ℝ) 1) :
    0 ≤ bill (Surface.entropy τ) x t u z :=
  intervalIntegral.integral_nonneg htu (fun s _ => work_pos hIn τ (aperture hx hz) s)

private theorem work_map (hIn : Surface.Drift.Input) (τ : Length.Band) (x : ℝ) :
    Measurable (fun q : ℝ × ℝ => work (Surface.entropy τ) (exp x*q.2) q.1) :=
  (Surface.Drift.measurable_work hIn τ).comp ((measurable_snd.const_mul _).prodMk measurable_fst)

theorem bill_measurable (hIn : Surface.Drift.Input) (τ : Length.Band) (x : ℝ)
    (htu : t ≤ u) : Measurable (bill (Surface.entropy τ) x t u) := by
  change Measurable (fun z => ∫ s in t..u, work (Surface.entropy τ) (exp x*z) s)
  simp only [intervalIntegral.integral_of_le htu]
  exact (work_map hIn τ x).stronglyMeasurable.integral_prod_left'.measurable

private theorem joint (hIn : Surface.Drift.Input) (τ : Length.Band) (hp : 0 < p)
    (hx : exp x ≤ 1/16) (htu : t ≤ u) :
    Integrable (fun q : ℝ × ℝ => work (Surface.entropy τ) (exp x*q.2) q.1)
      ((volume.restrict (Ioc t u)).prod (Potential.Power.law p)) := by
  let _ := probability hp
  refine (integrable_prod_iff (work_map hIn τ x).aestronglyMeasurable).mpr
    ⟨.of_forall (Surface.Drift.Solo.work_integrable hIn τ hp hx),?_⟩
  have hm : IntegrableOn (motion (Surface.entropy τ) p x) (Ioc t u) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le htu).mp
      (local_integral (Surface.Drift.Solo.work_weighted hIn τ zero_lt_one hp hx 0) t u)
  refine hm.congr (.of_forall fun s => ?_)
  exact integral_congr_ae ((support p).mono fun z hz =>
    (Real.norm_of_nonneg (work_pos hIn τ (aperture hx hz) s)).symm)

theorem bill_ratio (hIn : Surface.Drift.Input) (τ : Length.Band) (hp : p ∈ Ioc (0:ℝ) (1/384))
    (hx : exp x ≤ 1/16) (htu : t ≤ u) {c : ℝ} (hc : c ∈ Icc (1:ℝ) 2) :
    IntegrableOn (fun z => bill (Surface.entropy τ) x t u (c*z)) (Icc (1/32:ℝ) (1/16)) ∧
    (∫ z in Icc (1/32:ℝ) (1/16), bill (Surface.entropy τ) x t u (c*z)) ≤
      (∫ s in t..u, budget (Surface.entropy τ) p x s)/p := by
  let _ := probability hp.1
  have hj := joint hIn τ hp.1 hx htu
  have hi : Integrable (bill (Surface.entropy τ) x t u) (Potential.Power.law p) := by
    change Integrable (fun z => ∫ s in t..u, work (Surface.entropy τ) (exp x*z) s) _
    simp only [intervalIntegral.integral_of_le htu]
    exact hj.integral_prod_right
  refine ⟨(ratio hp (bill_measurable hIn τ x htu) (bill_pos hIn τ hx htu) hi hc).1,
    (ratio hp (bill_measurable hIn τ x htu) (bill_pos hIn τ hx htu) hi hc).2.trans
      (div_le_div_of_nonneg_right ?_ hp.1.le)⟩
  have he : (∫ z, bill (Surface.entropy τ) x t u z ∂Potential.Power.law p) =
      ∫ s in t..u, motion (Surface.entropy τ) p x s := by
    simp only [bill,intervalIntegral.integral_of_le htu]
    exact (integral_integral_swap (f := fun s z => work (Surface.entropy τ) (exp x*z) s) hj).symm
  rw [he]
  refine intervalIntegral.integral_mono_on htu
    (local_integral (Surface.Drift.Solo.work_weighted hIn τ zero_lt_one hp.1 hx 0) t u)
    (budget_integrable hIn τ hp.1 hx t u) ?_
  intro s _
  exact (le_add_of_nonneg_left (retained_nonneg hIn τ p s)).trans
    ((le_add_of_nonneg_right (Surface.Drift.profile_order hIn τ hp.1 hx s)).trans (action_le hIn τ hp.1 hx s))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Fixed.Mixed
end
