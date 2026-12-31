module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Distance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Contraction for the coupled update, using the high estimate
only on the actual kernels. One backward step and one forward
step both use the old coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration

open Filter
open scoped Topology

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {C b D γ r a : ℝ} {M : ℕ}

variable {d : Data E U} {init : U → E} {step : ℕ → E → E} {mask : ℕ → Bool}
    {x y z : State E U} {ρ θ ε δ : ℝ}

local notation "σ" => slack b D γ
local notation "τ" => rate b D γ
variable (h : Budget M C b D γ) (hd : d.Bounds C b D γ)
    (hf : d.Local init step r (slack b D γ * rate b D γ / 2))

variable (hr : 2*a ≤ r) (hx : Close (slack b D γ) (rate b D γ) a x 0) (hy : Close (slack b D γ) (rate b D γ) a y 0)
    (vx : d.Valid x) (vy : d.Valid y) (hc : Close (slack b D γ) (rate b D γ) ε x y)
include h hd hf hr hx hy vx vy hc

theorem feed_close (j : ℕ) :
    ‖d.feed init step x j - d.feed init step y j‖ ≤ 2 * σ * (ε * τ^j) := by
  have he : 0 ≤ ε := (norm_nonneg _).trans hc.start
  have hs := h.slack_pos
  have ht := h.rate_pos
  cases j with
  | zero =>
    have hx' : ‖x.v‖ ≤ a := by simpa only [show (0 : State E U).v = 0 from rfl,sub_zero] using hx.start
    have hy' : ‖y.v‖ ≤ a := by simpa only [show (0 : State E U).v = 0 from rfl,sub_zero] using hy.start
    have ha := (norm_nonneg _).trans hx'
    rw [Data.feed,Data.feed,pow_zero,mul_one]
    refine (hf.initial _ (by linarith only [hx',ha,hr]) _ (by linarith only [hy',ha,hr])).trans
      (mul_le_mul ?_ hc.start (norm_nonneg _) (by positivity))
    linarith only [hs,mul_le_of_le_one_right hs.le h.short]
  | succ j =>
    rw [Data.feed,Data.feed,add_sub_add_comm,← map_sub,pow_succ]
    have hg : d.Q j (x.high j - y.high j) = 0 := by rw [map_sub,vx j,vy j,sub_self]
    have hu := (hd.high j _ hg).trans (mul_le_mul h.forward (hc.high j)
      (norm_nonneg _) (by positivity))
    have hl := (hf.layer j _ (field_small h hd hx hr j) _ (field_small h hd hy hr j)).trans
      (mul_le_mul_of_nonneg_left (field_close h hd hc j) (by positivity))
    exact (norm_add_le _ _).trans ((add_le_add hu hl).trans_eq (by ring))

theorem adjust_close (j : ℕ) :
    ‖d.adjust init step x j - d.adjust init step y j‖ ≤ (1+2*C)*σ * (ε * τ^j) := by
  unfold Data.adjust
  rw [sub_sub_sub_comm,← map_sub]
  have hu := ((d.Q j).le_opNorm _).trans
    (mul_le_mul (hd.read j) (feed_close h hd hf hr hx hy vx vy hc j) (norm_nonneg _) h.nonneg)
  exact (norm_sub_le _ _).trans ((add_le_add (hc.low j) hu).trans_eq (by ring))

theorem contract (mask : ℕ → Bool) :
    Close σ τ (ε/2) (d.sweep init step mask x) (d.sweep init step mask y) := by
  have he : 0 ≤ ε := (norm_nonneg _).trans hc.start
  have hs := h.slack_pos
  have ht := h.rate_pos
  have hC := h.nonneg
  have ha := adjust_close h hd hf hr hx hy vx vy hc
  have hcost := h.room
  unfold cost at hcost
  refine ⟨?_,fun j => ?_,fun j => ?_⟩
  · refine (ha 0).trans ?_
    rw [pow_zero,mul_one]
    exact (mul_le_mul_of_nonneg_right h.low_cost he).trans_eq (by ring)
  · simp only [Data.sweep]
    split
    · rw [← map_sub]
      refine ((d.R j).le_opNorm _).trans
        ((mul_le_mul (hd.back j) (ha (j+1)) (norm_nonneg _)
          (mul_nonneg hC h.boost_pos.le)).trans ?_)
      have hm : C * (1+2*C) * σ ≤ 1/2 :=
        le_trans (mul_le_mul_of_nonneg_right (by linarith only [hC]) hs.le) hcost
      rw [pow_succ]
      calc
        _ = C * (1+2*C) * σ * (boost b D * τ) * (ε * τ^j) := by ring
        _ ≤ 1/2 * σ * (ε * τ^j) := by
          rw [h.back]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm hs.le) (by positivity)
        _ = _ := by ring
    rw [sub_self,norm_zero]
    positivity
  simp only [Data.sweep]
  rw [sub_sub_sub_comm,add_sub_add_comm,← map_sub,← map_sub]
  have hl := ((d.lift j).le_opNorm _).trans (mul_le_mul (hd.lift j) (ha j) (norm_nonneg _) hC)
  have hu := ((d.S j).le_opNorm _).trans (mul_le_mul (hd.insert j) (hc.low j) (norm_nonneg _) hC)
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add hl (feed_close h hd hf hr hx hy vx vy hc j))) hu).trans ?_)
  have hh := mul_le_mul_of_nonneg_right hcost (show 0 ≤ ε * τ^j by positivity)
  linarith only [hh]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration
end
