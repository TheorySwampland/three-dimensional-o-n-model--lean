module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Restore
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A common small disk for the finite product, scaled by the number of sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation

open MeasureTheory Filter Reference Reflect.Readout
open scoped Classical Topology

open Finset hiding expect
open Metric
open Real (log exp)

namespace Tilt

variable {A : Type} [MeasurableSpace A] {t : Tilt A} {δ K : ℝ}

structure Disk (t : Tilt A) (δ K : ℝ) : Prop where
  pos : 0 < δ
  price : 0 ≤ K
  small : K * δ ≤ log (3/2)
  smooth : ∀ x a, DifferentiableOn ℂ (t.u x a) (ball 0 δ)
  bound : ∀ x a, ∀ z ∈ ball (0:ℂ) δ, ‖t.u x a z‖ ≤ K * ‖z‖

def disk (t : Tilt A) (δ : ℝ) := δ / (t.zone.card + 1:ℝ)

namespace Disk

variable (h : Disk t δ K) {z : ℂ}

include h in
theorem inside (hz : z ∈ ball (0:ℂ) (t.disk δ)) : z ∈ ball (0:ℂ) δ :=
  ball_subset_ball (div_le_self h.pos.le (by simp : (1:ℝ) ≤ t.zone.card + 1)) hz

include h in
theorem analytic (hz : z ∈ ball (0:ℂ) (t.disk δ)) (S : Finset Site) (w : Site → A) :
    AnalyticAt ℂ (t.raw S w) z :=
  Finset.analyticAt_fun_prod _ fun x _ =>
    analyticAt_const.add ((h.smooth x _).analyticOnNhd isOpen_ball z (h.inside hz))

include h in
theorem close (hz : z ∈ ball (0:ℂ) (t.disk δ)) (S : Finset Site) (w : Site → A) :
    ‖t.raw S w z - 1‖ ≤ 1/2 := by
  have hp := h.price
  have hu : ‖z‖ * (↑t.zone.card + 1) ≤ δ := by
    apply (le_div_iff₀ (by positivity)).mp
    simpa only [Metric.mem_ball,dist_zero_right,disk] using
      (Metric.mem_ball.mp hz).le
  have hc : (((t.zone \ S).card):ℝ) ≤ (t.zone.card:ℝ) + 1 := by
    have ha : (t.zone \ S).card ≤ t.zone.card := card_le_card sdiff_subset
    exact (Nat.cast_le.mpr ha).trans (by simp)
  have hb : ∑ x ∈ t.zone \ S, ‖t.u x (w x) z‖ ≤ log (3/2) := by
    refine (sum_le_sum fun x _ => h.bound x (w x) _ (h.inside hz)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ K * ‖z‖)).trans ?_
    rw [mul_comm, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hu hp).trans h.small
  refine ((t.zone \ S).norm_prod_one_add_sub_one_le (fun x => t.u x (w x) z)).trans ?_
  have he := Real.exp_le_exp.mpr hb
  rw [Real.exp_log (by norm_num : (0:ℝ) < 3/2)] at he
  linarith

include h in
theorem upper (hz : z ∈ ball (0:ℂ) (t.disk δ)) (S : Finset Site) (w : Site → A) :
    ‖t.raw S w z‖ ≤ 3/2 := by
  have he := (norm_sub_norm_le ..).trans (h.close hz S w)
  rw [norm_one] at he
  linarith

variable [Fintype A] [Nonempty A] [MeasurableSingletonClass A]

include h in
theorem lower (hz : z ∈ ball (0:ℂ) (t.disk δ)) : 1/2 ≤ ‖t.partition z‖ := by
  let f := fun w => t.raw ∅ w z
  have hm : Measurable f := by
    let g := fun x => f (complete (t.zone \ ∅) x)
    have he : f = g ∘ (t.zone \ ∅).restrict :=
      funext fun w => congrFun (complete_eq (t.raw_support ∅) w) z
    rw [he]
    exact (measurable_of_countable g).comp (measurable_restrict _)
  have hi : Integrable f t.base.toMeasure :=
    (integrable_const (3/2:ℝ)).mono' hm.aestronglyMeasurable (.of_forall (h.upper hz ∅))
  have he : ‖t.partition z - 1‖ ≤ 1/2 := by
    have hb := norm_integral_le_of_norm_le_const (μ := t.base.toMeasure)
      (f := fun w => f w - 1) (.of_forall (h.close hz ∅))
    rw [integral_sub hi (integrable_const _),integral_const,probReal_univ,one_smul,mul_one] at hb
    exact hb
  rw [norm_sub_rev] at he
  have hl := (norm_sub_norm_le ..).trans he
  rw [norm_one] at hl
  linarith

end Disk
end Tilt

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation
end
