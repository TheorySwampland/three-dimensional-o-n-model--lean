module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Mixed.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Fixed.Mixed.Work
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Mixed.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Fixed.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Driver
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Mixed.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Input
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Mixed.Average

/-! The endpoint cost and each shifted time segment fit into a common
symmetric window of the original thermal budget. -/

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

theorem toll_bound (hIn : Surface.Drift.Input) (τ : Length.Band) (hp : p ∈ Ioc (0:ℝ) (1/384))
    (hx : exp x ≤ 1/16) (htu : t ≤ u) :
    IntegrableOn (toll (Surface.entropy τ) x t u) (Icc (1/32:ℝ) (1/16)) ∧
    (∫ z in Icc (1/32:ℝ) (1/16), toll (Surface.entropy τ) x t u z) ≤
      3 * ((∫ s in t..u, budget (Surface.entropy τ) p x s)/p) := by
  have hh := bill_ratio hIn τ hp hx htu (c := 1) (by norm_num)
  simp only [one_mul] at hh
  have hj := bill_ratio hIn τ hp hx htu (c := 2) (by norm_num)
  refine ⟨(hj.1.const_mul 2).add hh.1,?_⟩
  unfold toll
  rw [integral_add (hj.1.const_mul 2) hh.1,integral_const_mul]
  linarith only [hh.2,hj.2]

theorem read_le (hIn : Surface.Drift.Input) (τ : Length.Band) (hp : p ∈ Ioc (0:ℝ) (1/384))
    (hx : exp x ≤ 1/16) (htu : t ≤ u) {z : ℝ} (hz : z ∈ Icc (1/32:ℝ) (1/16)) :
    |Radial.endpoint (Surface.entropy τ) (exp x*z) t u - Equator.Loop.Time.profile (Surface.entropy τ) p (t,x)| ≤
      fee (Surface.entropy τ) p x t u + Equator.Loop.Time.Fixed.Mixed.price p * toll (Surface.entropy τ) x t u z := by
  obtain ⟨h₁,h₂⟩ := twice (label hz x)
  have h := endpoint hIn τ hp hx (label hz x) htu
  rw [intervalIntegral.integral_add ((Surface.Drift.price_integrable hIn τ (valid hx h₂) t u).const_mul 2)
    (Surface.Drift.price_integrable hIn τ (valid hx h₁) t u), intervalIntegral.integral_const_mul,
    mul_left_comm (2:ℝ) (exp x)] at h
  exact h

theorem endpoint_integrable (hIn : Surface.Drift.Input) (τ : Length.Band) (hp : p ∈ Ioc (0:ℝ) (1/384))
    (hx : exp x ≤ 1/16) (htu : t ≤ u) :
    IntegrableOn (fun z => |Radial.endpoint (Surface.entropy τ) (exp x*z) t u -
      Equator.Loop.Time.profile (Surface.entropy τ) p (t,x)|) (Icc (1/32:ℝ) (1/16)) := by
  have h := (Radial.measurable (Surface.strip τ)).comp
    (show Measurable (fun z : ℝ => ((t,u),exp x*z)) by fun_prop)
  have hm : Measurable (fun z => Radial.endpoint (Surface.entropy τ) (exp x*z) t u) := by
    simpa only [Function.comp_def] using h
  have hi : IntegrableOn (fun _ : ℝ => fee (Surface.entropy τ) p x t u) (Icc (1/32:ℝ) (1/16)) :=
    integrable_const _
  refine (hi.add
    ((toll_bound hIn τ hp hx htu).1.const_mul (Equator.Loop.Time.Fixed.Mixed.price p))).mono'
      ((hm.sub_const _).abs.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
  rw [Real.norm_eq_abs,abs_abs]
  exact read_le hIn τ hp hx htu hz

theorem shifted_integrable (hIn : Surface.Drift.Input) (τ : Length.Band) (hp : p ∈ Ioc (0:ℝ) (1/384))
    (hx : exp x ≤ 1/16) (htu : t ≤ u) (s : ℝ) :
    IntegrableOn (fun z => |Radial.endpoint (Surface.entropy τ) (exp x*z) t u -
      Equator.Loop.Time.profile (Surface.entropy τ) p (s,x)|) (Icc (1/32:ℝ) (1/16)) := by
  have h := (Radial.measurable (Surface.strip τ)).comp
    (show Measurable (fun z : ℝ => ((t,u),exp x*z)) by fun_prop)
  have hm : Measurable (fun z => Radial.endpoint (Surface.entropy τ) (exp x*z) t u) := by
    simpa only [Function.comp_def] using h
  refine ((endpoint_integrable hIn τ hp hx htu).add
    (integrable_const |Equator.Loop.Time.profile (Surface.entropy τ) p (t,x) - Equator.Loop.Time.profile (Surface.entropy τ) p (s,x)|)).mono'
      ((hm.sub_const _).abs.aestronglyMeasurable) ?_
  filter_upwards with z
  rw [Real.norm_eq_abs,abs_abs]
  exact abs_sub_le _ _ _


variable {R s a c : ℝ}

theorem window_nonneg (hIn : Surface.Drift.Input) (τ : Length.Band) (hp : 0 < p)
    (hx : exp x ≤ 1/16) (hR : 0 ≤ R) (s : ℝ) :
    0 ≤ window (Surface.entropy τ) p x R s :=
  intervalIntegral.integral_nonneg (neg_le_self hR) fun z _ =>
    zero_le_one.trans (budget_one hIn τ hp hx (s+z))

theorem segment (hIn : Surface.Drift.Input) (τ : Length.Band) (hp : 0 < p)
    (hx : exp x ≤ 1/16) (hl : s-R ≤ t) (htu : t ≤ u) (hr : u ≤ s+R) :
    (∫ v in t..u, budget (Surface.entropy τ) p x v) ≤ window (Surface.entropy τ) p x R s := by
  rw [window,intervalIntegral.integral_comp_add_left,← sub_eq_add_neg]
  exact intervalIntegral.integral_mono_interval hl htu hr
    (.of_forall fun z => zero_le_one.trans (budget_one hIn τ hp hx z))
    (budget_integrable hIn τ hp hx _ _)

private theorem forward (hIn : Surface.Drift.Input) (τ : Length.Band) (hp : 0 < p)
    (hx : exp x ≤ 1/16) (hl : s-R ≤ t) (htu : t ≤ u) (hr : u ≤ s+R) :
    |Equator.Loop.Time.profile (Surface.entropy τ) p (u,x) - Equator.Loop.Time.profile (Surface.entropy τ) p (t,x)| ≤
      window (Surface.entropy τ) p x R s := by
  have hd := local_integral (Surface.Drift.driver_weighted hIn τ zero_lt_one hp hx) t u
  have hi : IntervalIntegrable (fun z => |driver (Surface.entropy τ) p x z|) volume t u := by
    simpa only [Real.norm_eq_abs] using hd.norm
  rw [Surface.Drift.driver_increment hIn τ hp hx t u]
  exact (intervalIntegral.abs_integral_le_integral_abs htu).trans
    ((intervalIntegral.integral_mono_on htu hi (budget_integrable hIn τ hp hx t u)
      (fun z _ => driver_le hIn τ hp hx z)).trans (segment hIn τ hp hx hl htu hr))

theorem shift (hIn : Surface.Drift.Input) (τ : Length.Band) (hp : 0 < p)
    (hx : exp x ≤ 1/16) (ht : |t-s| ≤ R) :
    |Equator.Loop.Time.profile (Surface.entropy τ) p (t,x) - Equator.Loop.Time.profile (Surface.entropy τ) p (s,x)| ≤
      window (Surface.entropy τ) p x R s := by
  have h := abs_le.mp ht
  rcases le_total s t with h₁|h₁
  · exact forward hIn τ hp hx (by linarith only [abs_nonneg (t-s),ht]) h₁
      (by linarith only [h.2])
  rw [abs_sub_comm]
  exact forward hIn τ hp hx (by linarith only [h.1]) h₁ (by linarith only [abs_nonneg (t-s),ht])

theorem shifted (hIn : Surface.Drift.Input) (τ : Length.Band) (hp : 0 < p)
    (hx : exp x ≤ 1/16) (ha : |a| ≤ R) (hc : |c| ≤ R) (hac : a ≤ c) (s : ℝ) :
    |Equator.Loop.Time.profile (Surface.entropy τ) p (s+a,x) - Equator.Loop.Time.profile (Surface.entropy τ) p (s,x)| +
      (∫ v in (s+a)..(s+c), budget (Surface.entropy τ) p x v) ≤ 2 * window (Surface.entropy τ) p x R s := by
  rw [two_mul]
  refine add_le_add (shift hIn τ hp hx (by rwa [add_sub_cancel_left])) ?_
  exact segment hIn τ hp hx (by linarith only [(abs_le.mp ha).1]) (add_le_add_right hac _)
    (add_le_add_right (abs_le.mp hc).2 _)


theorem average (hIn : Surface.Drift.Input) (τ : Length.Band) (hp : p ∈ Ioc (0:ℝ) (1/384))
    (hx : exp x ≤ 1/16) (htu : t ≤ u) :
    (∫ z in Icc (1/32:ℝ) (1/16), |Radial.endpoint (Surface.entropy τ) (exp x*z) t u -
      Equator.Loop.Time.profile (Surface.entropy τ) p (t,x)|) ≤
      3*Equator.Loop.Time.Fixed.Mixed.price p * budget (Surface.entropy τ) p x t +
        (3*Equator.Loop.Time.Fixed.Mixed.price p+3*Equator.Loop.Time.Fixed.Mixed.price p/p) * ∫ s in t..u, budget (Surface.entropy τ) p x s := by
  have hi := endpoint_integrable hIn τ hp hx htu
  obtain ⟨hj,hb⟩ := toll_bound hIn τ hp hx htu
  have hk : IntegrableOn (fun _ : ℝ => fee (Surface.entropy τ) p x t u) (Icc (1/32:ℝ) (1/16)) :=
    integrable_const _
  have he := setIntegral_mono_on hi (hk.add (hj.const_mul (Equator.Loop.Time.Fixed.Mixed.price p))) measurableSet_Icc
    (fun _ hz => read_le hIn τ hp hx htu hz)
  simp only [Pi.add_apply] at he
  rw [integral_add hk (hj.const_mul (Equator.Loop.Time.Fixed.Mixed.price p)),width,integral_const_mul] at he
  exact he.trans (bound (price_pos hp.1).le (zero_le_one.trans (budget_one hIn τ hp.1 hx t))
    (intervalIntegral.integral_nonneg htu fun s _ => zero_le_one.trans (budget_one hIn τ hp.1 hx s))
    hb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Fixed.Mixed
end
