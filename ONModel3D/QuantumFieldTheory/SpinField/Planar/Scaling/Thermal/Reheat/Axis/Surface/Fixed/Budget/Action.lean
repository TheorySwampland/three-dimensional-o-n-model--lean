module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Budget.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Bound.Measurable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Solo.Work
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Driver
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Solo.Moment
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Budget.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Solo
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Solo.Flux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The three positive terms retained by the signed transport inequality
have a common upper bound, affine in the smoothed driver. -/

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

theorem retained_measurable (_hIn : Surface.Drift.Input) (τ : Length.Band) (p : ℝ) :
    Measurable (retained (Surface.entropy τ) p) :=
  Solo.Profile.measurable (Surface.strip τ) (f := fun _ : ℝ => q p 1)
    (Solo.q_measurable measurable_const measurable_const measurable_snd) measurable_id'

theorem motion_measurable (hIn : Surface.Drift.Input) (τ : Length.Band) (hp : 0 < p) (x : ℝ) :
    Measurable (motion (Surface.entropy τ) p x) := by
  let _ := Potential.Power.probability hp
  have hm : Measurable (fun q : ℝ × ℝ => (exp x*q.2,q.1)) :=
    (measurable_snd.const_mul _).prodMk measurable_fst
  exact ((Surface.Drift.measurable_work hIn τ).comp hm).stronglyMeasurable.integral_prod_right'.measurable

theorem action_measurable (hIn : Surface.Drift.Input) (τ : Length.Band) (hp : 0 < p) (x : ℝ) :
    Measurable (Equator.Loop.Time.Fixed.action (Surface.entropy τ) p x) :=
  ((retained_measurable hIn τ p).add (motion_measurable hIn τ hp x)).add
    (angle_measurable (Surface.strip τ) hp x)

theorem retained_nonneg (_hIn : Surface.Drift.Input) (τ : Length.Band) (p t : ℝ) :
    0 ≤ retained (Surface.entropy τ) p t :=
  Solo.Profile.nonneg (Surface.strip τ) (f := q p 1)
    (fun _ h => le_min (rpow_nonneg (div_nonneg h.1.le zero_le_one) _) zero_le_one) t

theorem action_nonneg (hIn : Surface.Drift.Input) (τ : Length.Band) (hp : 0 < p)
    (hx : exp x ≤ 1/16) (t : ℝ) : 0 ≤ Equator.Loop.Time.Fixed.action (Surface.entropy τ) p x t :=
  add_nonneg (add_nonneg (retained_nonneg hIn τ p t) (Surface.Drift.Solo.work_positive hIn τ hp hx t))
    (Surface.Drift.profile_order hIn τ hp hx t)

theorem retained_weighted (hIn : Surface.Drift.Input) (τ : Length.Band) (ha : 0 < α) (p t : ℝ) :
    Weighted α (retained (Surface.entropy τ) p) t := by
  simpa only [exp_zero,retained] using Surface.Drift.Solo.q_weighted hIn τ ha p 0 t

theorem action_weighted (hIn : Surface.Drift.Input) (τ : Length.Band) (ha : 0 < α)
    (hp : 0 < p) (hx : exp x ≤ 1/16) (t : ℝ) :
    Weighted α (Equator.Loop.Time.Fixed.action (Surface.entropy τ) p x) t :=
  ((retained_weighted hIn τ ha p t).add (Surface.Drift.Solo.work_weighted hIn τ ha hp hx t)).add
    (Surface.Drift.Solo.angle_weighted hIn τ ha hp hx t)

theorem action_eq (hIn : Surface.Drift.Input) (τ : Length.Band) (ha : 0 < α)
    (hp : 0 < p) (hx : exp x ≤ 1/16) (t : ℝ) :
    smooth α (Equator.Loop.Time.Fixed.action (Surface.entropy τ) p x) t =
      smooth α (retained (Surface.entropy τ) p) t + smooth α (motion (Surface.entropy τ) p x) t +
        smooth α (fun u => angleRate (Surface.entropy τ) p (u,x)) t := by
  have hz := retained_weighted hIn τ ha p t
  have hw : Weighted α (motion (Surface.entropy τ) p x) t := Surface.Drift.Solo.work_weighted hIn τ ha hp hx t
  exact (Solo.smooth_sum (hz.add hw) (Surface.Drift.Solo.angle_weighted hIn τ ha hp hx t)).trans
    (congrArg (· + _) (Solo.smooth_sum hz hw))


theorem action_cost (hIn : Surface.Drift.Input) (ha : 0 < α) (hu : α < 1/64) :
    ∃ p₀ : ℝ, 0 < p₀ ∧ p₀ ≤ 1/384 ∧ ∀ p ∈ Ioc (0:ℝ) p₀,
    ∀ᶠ x in atBot, ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : Length.Band, ∀ t,
      smooth α (Equator.Loop.Time.Fixed.action (Surface.entropy τ) p x) t ≤ C + 128*smooth α (driver (Surface.entropy τ) p x) t := by
  obtain ⟨δ,C,K,hδ,hδ',hC,hK,h⟩ := Surface.Drift.Solo.bound hIn ha hu
  obtain ⟨p₀,hp₀,hp₀',hs⟩ := Equator.Loop.Time.Fixed.small hC
  obtain ⟨B,hB,hb⟩ := Surface.Drift.Solo.strip_bound hIn ha
  refine ⟨p₀,hp₀,hp₀',?_⟩
  intro p hp
  have h₀ : p ∈ Ioc (0:ℝ) (1/12) :=
    ⟨hp.1,by linarith only [hp.2,hp₀']⟩
  filter_upwards [hs p hp,tendsto_exp_atBot.eventually (gt_mem_nhds hδ)] with x hx h₁
  have h₂ := h₁.trans hδ'
  have h₃ : exp x ∈ Ioc (0:ℝ) 1 := ⟨exp_pos _,by linarith only [h₂]⟩
  refine ⟨128*(K+π*B),by positivity,fun τ t => ?_⟩
  rw [action_eq hIn τ ha hp.1 h₂.le]
  have hz := smooth_nonneg ha (retained_nonneg hIn τ p) t
  have hw := smooth_nonneg ha (Surface.Drift.Solo.work_positive hIn τ hp.1 h₂.le) t
  have hm := Surface.Drift.Solo.mask_lower hIn τ ha hC.le hp.1 h₃ hx t
  have hh := Equator.Loop.Time.Fixed.charge hz hw (Surface.Drift.Solo.cap_nonneg hIn τ ha p x t) hp.1 hm (h τ p h₀ x t h₁.le)
  exact hh.trans (add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_of_le_one_right hK.le (rpow_le_one h₃.1.le h₃.2 (by norm_num)))
      (mul_le_mul_of_nonneg_left (hb τ t) pi_pos.le)) (by norm_num)) le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Fixed
end
