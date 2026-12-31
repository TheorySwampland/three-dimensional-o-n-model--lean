module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Budget.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Fixed.Budget.Slope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Solo.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Driver
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Fixed.Budget.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Fixed.Budget.Reserve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

/-! A measurable and integrable positive budget controlled by the
smoothed time derivative, with constants chosen before the temperature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Fixed

open Equator Equator.Loop Equator.Loop.Time Equator.Loop.Time.Fixed

open MeasureTheory Real Filter Set
open UniqueCFT.Selection UniqueCFT.Selection.Loop
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open scoped Topology

open StatisticalMechanics
open Solo (signal q)
variable {α p x : ℝ}

theorem reserve_measurable (_hIn : Surface.Drift.Input) (τ : Length.Band) (x : ℝ) :
    Measurable (reserve (Surface.entropy τ) x) := by
  have hm : Measurable (pairLog (Surface.entropy τ)) :=
    (Probe.Straight.reading_continuous (Surface.strip τ)).measurable
  exact hm.add (Solo.measurable_soloError (Surface.strip τ) measurable_exp measurable_const)

theorem reserve_integrable (hIn : Surface.Drift.Input) (τ : Length.Band)
    (hx : exp x ≤ 1/16) (a b : ℝ) :
    IntervalIntegrable (reserve (Surface.entropy τ) x) volume a b := by
  have hh := local_integral (Surface.Drift.Solo.strip_weighted hIn τ zero_lt_one 0) a b
  have he : IntervalIntegrable (Solo.error (Surface.entropy τ) (exp x)) volume a b := by
    let B := 8*(|Surface.siteBound|+1)
    have hu : Continuous (fun u : ℝ => B*(exp u)^2) := by fun_prop
    have hm : Measurable (Solo.error (Surface.entropy τ) (exp x)) :=
      Solo.measurable_soloError (Surface.strip τ) measurable_exp measurable_const
    rw [intervalIntegrable_iff]
    refine ((intervalIntegrable_iff.mp (hu.intervalIntegrable a b))).mono'
      hm.aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_eq_abs]
    exact Solo.abs_soloError (Surface.strip τ) (exp z) (by linarith only [hx])
  exact hh.add he

theorem budget_measurable (hIn : Surface.Drift.Input) (τ : Length.Band) (hp : 0 < p) (x : ℝ) :
    Measurable (budget (Surface.entropy τ) p x) :=
  ((measurable_const.add (action_measurable hIn τ hp x)).add (reserve_measurable hIn τ x)).add
    (continuous_abs.measurable.comp (Surface.Drift.driver_measurable hIn τ hp x))

theorem budget_integrable (hIn : Surface.Drift.Input) (τ : Length.Band) (hp : 0 < p)
    (hx : exp x ≤ 1/16) (a b : ℝ) :
    IntervalIntegrable (budget (Surface.entropy τ) p x) volume a b := by
  have hi := local_integral (action_weighted hIn τ zero_lt_one hp hx 0) a b
  have hd := local_integral (Surface.Drift.driver_weighted hIn τ zero_lt_one hp hx) a b
  have hu : IntervalIntegrable (fun u => |driver (Surface.entropy τ) p x u|) volume a b := by
    simpa only [Real.norm_eq_abs] using hd.norm
  exact ((intervalIntegrable_const.add hi).add (reserve_integrable hIn τ hx a b)).add hu


structure Supported (α B D : ℝ) (G Y : ℝ → ℝ) : Prop where
  measurable : Measurable Y
  nonneg : ∀ t, 0 ≤ Y t
  weighted : ∀ t, Weighted α Y t
  bound : ∀ t, smooth α Y t ≤ B + D*smooth α G t

theorem support_at (hIn : Surface.Drift.Input) (τ : Length.Band) (ha : 0 < α)
    (hp : 0 < p) (hx : exp x ≤ 1/16) {B K : ℝ} (_hB : 0 ≤ B) (hK : 0 ≤ K)
    (h : ∀ t, smooth α (Equator.Loop.Time.Fixed.action (Surface.entropy τ) p x) t ≤ B + 128*smooth α (driver (Surface.entropy τ) p x) t)
    (hr : ∀ t, Weighted α (reserve (Surface.entropy τ) x) t ∧
      smooth α (reserve (Surface.entropy τ) x) t ≤ K*(1+smooth α (Equator.Loop.Time.Fixed.action (Surface.entropy τ) p x) t)) :
    Supported α ((1+(1+8*π)*K)*(1+B)) ((1+(1+8*π)*K)*128+1)
      (driver (Surface.entropy τ) p x) (budget (Surface.entropy τ) p x) := by
  let G := driver (Surface.entropy τ) p x
  let W := fun u => |G u|
  have hg (t : ℝ) : Weighted α G t :=
    (Surface.Drift.driver_weighted hIn τ ha hp hx).all ha (Surface.Drift.driver_measurable hIn τ hp x) t
  have hw (t : ℝ) : Weighted α W t := by
    simpa only [Weighted,W,abs_mul,abs_of_nonneg (timeKernel_nonneg ha _)] using (hg t).abs
  have hh := action_weighted hIn τ ha hp hx
  refine ⟨budget_measurable hIn τ hp x,fun t => zero_le_one.trans (budget_one hIn τ hp hx t),
    fun t => (((weighted_const ha 1 t).add (hh t)).add (hr t).1).add (hw t),
    ?_⟩

  intro t
  have hi := weighted_const ha 1 t
  have hm := (hr t).1
  have h₁ := Solo.smooth_mono ha (hw t) ((hg t).add (hm.scale (8*π)))
    (driver_abs hIn τ hp hx)
  rw [Solo.smooth_sum (hg t) (hm.scale (8*π)),Solo.smooth_scale] at h₁
  have hc : smooth α (fun _ => 1) t = 1 := by
    simpa only [smooth,mul_one] using kernel_mass ha
  change smooth α (fun u => 1+Equator.Loop.Time.Fixed.action (Surface.entropy τ) p x u + reserve (Surface.entropy τ) x u + W u) t ≤ _
  rw [Solo.smooth_sum ((hi.add (hh t)).add hm) (hw t),Solo.smooth_sum (hi.add (hh t)) hm,
    Solo.smooth_sum hi (hh t),hc]
  exact Equator.Loop.Time.Fixed.all_terms hK (h t) (hr t).2 h₁

theorem support_small (hIn : Surface.Drift.Input) (ha : 0 < α) (hu : α < 1/64) :
    ∃ p₀ : ℝ, 0 < p₀ ∧ p₀ ≤ 1/384 ∧ ∀ p ∈ Ioc (0:ℝ) p₀, ∀ᶠ x in atBot,
      ∃ B D : ℝ, 0 ≤ B ∧ 0 < D ∧ ∀ τ : Length.Band,
        Supported α B D (driver (Surface.entropy τ) p x) (budget (Surface.entropy τ) p x) := by
  obtain ⟨p₀,hp₀,hp₀',h⟩ := action_cost hIn ha hu
  refine ⟨p₀,hp₀,hp₀',?_⟩
  intro p hp
  have hp' : p ∈ Ioc (0:ℝ) (1/12) := ⟨hp.1,by linarith only [hp.2,hp₀']⟩
  filter_upwards [h p hp,reserve_bound hIn ha hu hp',
    tendsto_exp_atBot.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/16))]
    with x h₁ h₂ hx
  obtain ⟨B,hB,hb⟩ := h₁
  obtain ⟨K,hK,hk⟩ := h₂
  refine ⟨(1+(1+8*π)*K)*(1+B),(1+(1+8*π)*K)*128+1,by positivity,by positivity,fun τ => ?_⟩
  exact support_at hIn τ ha hp.1 hx.le hB hK (hb τ) (hk τ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Fixed
end
