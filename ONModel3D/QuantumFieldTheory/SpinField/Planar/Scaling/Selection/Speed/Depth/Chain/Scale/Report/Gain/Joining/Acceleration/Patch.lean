module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Along
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A common neighborhood for the derivative estimates and the
complex extensions of the elementary maps. Both the terminal
and the infinite iterations remain in this same neighborhood. -/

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

theorem Holomorphic.mono {r' : ℝ} (h : Holomorphic s r curve start advance) (hr : r' ≤ r)
        : Holomorphic s r' curve start advance := by
  exact ⟨h.read,h.insert,h.linear,h.back,h.menu,fun {_} hf hb =>
    h.initial hf (fun t ht => (hb t ht).trans hr),fun j {_} hf hb =>
    h.layer j hf (fun t ht => (hb t ht).trans hr)⟩

structure Patch (M : ℕ) (C b D γ L s r : ℝ) (curve : ℂ → Data E U)
    (start : ℂ → U → E) (advance : ℂ → ℕ → E → E) : Prop where
  positive : 0 < s
  unit : s ≤ 1
  cost : 0 < L
  regular : Holomorphic s r curve start advance
  trial : ∀ t ∈ ball (0:ℂ) s, Trial M C b D γ r (price C L * ‖t‖)
      (curve t) (start t) (advance t)

theorem Input.patch (h : Input C b D γ L curve start advance) (hb : Budget M C b D γ)
    (hh : ∃ R > (0:ℝ), ∀ᶠ s in 𝓝[>] (0:ℝ), Holomorphic s R curve start advance) :
    ∃ s r, Patch M C b D γ L s r curve start advance := by
  obtain ⟨R,hR,hH⟩ := hh
  obtain ⟨r,hr,hl⟩ := h.small _ (half_pos (mul_pos hb.slack_pos hb.rate_pos))
  have hu : Tendsto (fun t : ℂ => 2*(price C L*‖t‖)) (𝓝 0) (𝓝 0) := by
    simpa using ((continuous_norm.tendsto (0:ℂ)).const_mul (price C L)).const_mul 2
  have ht : ∀ᶠ t in 𝓝 (0:ℂ), Trial M C b D γ (min R r) (price C L * ‖t‖)
      (curve t) (start t) (advance t) := by
    filter_upwards [hl,h.linear,h.origin,hu.eventually_le_const (lt_min hR hr)] with t ht hn ho he
    have hm := min_le_right R r
    refine ⟨hb,hn,⟨ht.zero,fun x hx y hy => ht.initial x (hx.trans hm) y (hy.trans hm),
      fun j x hx y hy => ht.layer j x (hx.trans hm) y (hy.trans hm)⟩,he,?_⟩
    exact (mul_le_mul_of_nonneg_left ho (by positivity : 0 ≤ 1+C^2)).trans_eq
      (by unfold price; ring)
  obtain ⟨a,ha,ht'⟩ := Metric.mem_nhds_iff.mp ht
  obtain ⟨s,hs,hs₀,hs₁,hs₂⟩ := (hH.and ((show ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s from self_mem_nhdsWithin).and
    (((eventually_lt_nhds ha).filter_mono nhdsWithin_le_nhds).and
     ((eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds)))).exists
  exact ⟨s,min R r,hs₀,hs₂.le,h.positive,hs.mono (min_le_left _ _),
    fun _ ht => ht' (ball_subset_ball hs₁.le ht)⟩

namespace Patch

variable (h : Patch M C b D γ L s r curve start advance)
include h

theorem smooth (mask : ℕ → Bool) (n : ℕ) :
    Smooth s (fun t => (curve t).iter (start t) (advance t) mask n) := by
  induction n with
  | zero => exact ⟨differentiableOn_const 0,fun _ => differentiableOn_const 0,
      fun _ => differentiableOn_const 0⟩
  | succ n ih =>
    refine h.regular.sweep ih ?_ ?_ mask
    · intro t ht
      have hu := h.trial t ht
      have ha := ((hu.iter mask n).1.start)
      rw [show (0 : State E U).v = 0 from rfl,sub_zero] at ha
      exact ha.trans (by linarith only [hu.room,hu.size])
    intro j t ht
    have hu := h.trial t ht
    exact field_small hu.scale hu.bounds (hu.iter mask n).1 hu.room j

end Patch

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration
end
