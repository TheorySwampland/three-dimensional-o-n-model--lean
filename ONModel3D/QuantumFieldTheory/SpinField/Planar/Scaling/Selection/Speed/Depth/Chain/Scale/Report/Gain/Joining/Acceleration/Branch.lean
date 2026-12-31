module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Patch
import Mathlib.Tactic.Ring

/-! Uniform convergence of the physical coordinates on one
disk yields holomorphy with no loss depending on the level. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration

open Filter
open scoped Topology

open Metric

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedSpace ℂ U]
    {curve : ℂ → Data E U} {start : ℂ → U → E} {advance : ℂ → ℕ → E → E}
    {C b D γ r s L : ℝ} {M : ℕ} {mask : ℕ → Bool}
    {X : ℂ → State E U}

private theorem divided {V : Type*} [NormedAddCommGroup V]
    {f : ℕ → ℂ → V} {g : ℂ → V} {c : ℝ}
    (h : ∀ n, ∀ t ∈ ball (0:ℂ) s, ‖f n t - g t‖ ≤ c/2^n) :
    TendstoUniformlyOn f g atTop (ball 0 s) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(halves c).eventually_lt_const hε] with n hn t ht
  rw [dist_comm,dist_eq_norm]
  exact (h n t ht).trans_lt hn

def Branch (b D γ C L s : ℝ) (curve : ℂ → Data E U)
    (start : ℂ → U → E) (advance : ℂ → ℕ → E → E)
    (mask : ℕ → Bool) (X : ℂ → State E U) : Prop :=
  ∀ t ∈ ball (0:ℂ) s, Solution (curve t) (start t) (advance t) mask
    (slack b D γ) (rate b D γ) (price C L * ‖t‖) (X t)

namespace Patch

variable (h : Patch M C b D γ L s r curve start advance)
    (hx : Branch b D γ C L s curve start advance mask X)
include h

theorem cost_le {t : ℂ} (ht : t ∈ ball (0:ℂ) s) : price C L * ‖t‖ ≤ price C L := by
  rw [mem_ball,dist_zero_right] at ht
  exact mul_le_of_le_one_right (price_pos C h.cost).le (ht.le.trans h.unit)

theorem exists_branch [CompleteSpace E] [CompleteSpace U] (mask : ℕ → Bool) :
    ∃ X, Branch b D γ C L s curve start advance mask X := by
  choose! X hX using fun t ht => (h.trial t ht).solve mask
  exact ⟨X,hX⟩

include hx

theorem tilt_uniform : TendstoUniformlyOn
    (fun n t => ((curve t).iter (start t) (advance t) mask n).v)
    (fun t => (X t).v) atTop (ball 0 s) := by
  refine divided (c := price C L) fun n t ht => ?_
  exact ((hx t ht).error n).start.trans
    (div_le_div_of_nonneg_right (h.cost_le ht) (by positivity))

theorem field_uniform (j : ℕ) : TendstoUniformlyOn
    (fun n t => (curve t).field ((curve t).iter (start t) (advance t) mask n) j)
    (fun t => (curve t).field (X t) j) atTop (ball 0 s) := by
  refine divided (c := 2*price C L*rate b D γ^j) fun n t ht => ?_
  have hu := h.trial t ht
  have hd := ((hx t ht).error n).mono hu.scale.slack_pos.le hu.scale.rate_pos.le
    (div_le_div_of_nonneg_right (h.cost_le ht) (by positivity))
  exact (field_close hu.scale hu.bounds hd j).trans_eq (by ring)

theorem tilt [CompleteSpace U] :
    DifferentiableOn ℂ (fun t => (X t).v) (ball 0 s) :=
  (h.tilt_uniform hx).tendstoLocallyUniformlyOn.differentiableOn
    (.of_forall fun n => (h.smooth mask n).tilt) isOpen_ball

theorem activity [CompleteSpace E] (j : ℕ) :
    DifferentiableOn ℂ (fun t => (curve t).field (X t) j) (ball 0 s) :=
  (h.field_uniform hx j).tendstoLocallyUniformlyOn.differentiableOn
    (.of_forall fun n => h.regular.field (h.smooth mask n) j) isOpen_ball

theorem origin : (X 0).v = 0 ∧ ∀ j, (curve 0).field (X 0) j = 0 := by
  have ht : (0:ℂ) ∈ ball 0 s := mem_ball_self h.positive
  have hu := h.trial 0 ht
  have hs := (hx 0 ht).small
  constructor
  · have hv := hs.start
    rw [show (0 : State E U).v = 0 from rfl,sub_zero,norm_zero,mul_zero] at hv
    exact norm_le_zero_iff.mp hv
  intro j
  have hf := field_close hu.scale hu.bounds hs j
  rw [Data.field_zero,sub_zero,norm_zero,mul_zero,zero_mul,mul_zero] at hf
  exact norm_le_zero_iff.mp hf

end Patch

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration
end
