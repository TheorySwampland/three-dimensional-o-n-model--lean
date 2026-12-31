module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Frame.Sides
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Strict side inequalities select the interior of the oriented cut, including the switching meridian. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal

open Set Metric Filter Real Biarc
open scoped RealInnerProductSpace Topology

variable {f k : Frame} {h H C l a b L : ℝ} {z x : ℂ} {y : Space} {F E : Set ℂ}

theorem Shoulder.interior_side (g : Shoulder C h l a b z F E f k)
    (ha : |a| ≤ 10) (hb : |b| ≤ 10) (hc : 0 ≤ C*h)
    (hx : ‖stereo x-f.base‖ < l) (hd : C*h < ‖stereo x-f.base‖)
    (hr : ‖stereo x-f.base‖ ≤ 1/100)
    (e : Bool) (hu : 0 < sign e (profile f k a b (stereo x))) :
    x ∈ interior (face e F E) := by
  have ht : Continuous (fun y => ⟪f.tangent,stereo y⟫) :=
    continuous_const.inner stereo_continuous
  have hn := (stereo_continuous.sub (continuous_const (y := f.base))).norm
  have hv : ∀ᶠ y in 𝓝 x, 0 < sign e (profile f k a b (stereo y)) := by
    unfold profile at hu ⊢
    rcases lt_trichotomy ⟪f.tangent,stereo x⟫ 0 with h|h|h
    · rw [ite_eq_left h] at hu
      filter_upwards [ht.continuousAt.eventually (gt_mem_nhds h),
        (sign_continuous e k a).continuousAt.eventually (lt_mem_nhds hu)] with y hy hy'
      rw [ite_eq_left (show ⟪f.tangent,stereo y⟫ < 0 from hy)]
      exact hy'
    · rw [ite_eq_right h.not_lt] at hu
      have hp := g.supports.across ha hb hc (stereo_unit x) h hd hr e hu
      filter_upwards [(sign_continuous e k a).continuousAt.eventually (lt_mem_nhds hp),
        (sign_continuous e f b).continuousAt.eventually (lt_mem_nhds hu)] with y hy hy'
      split
      · exact hy
      exact hy'
    rw [ite_eq_right h.not_gt] at hu
    filter_upwards [ht.continuousAt.eventually (lt_mem_nhds h),
      (sign_continuous e f b).continuousAt.eventually (lt_mem_nhds hu)] with y hy hy'
    have hy₀ : 0 < ⟪f.tangent,stereo y⟫ := hy
    rw [ite_eq_right hy₀.not_gt]
    exact hy'
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [hv,hn.continuousAt.eventually (gt_mem_nhds hx),
    hn.continuousAt.eventually (lt_mem_nhds hd)] with y hy hl hw
  exact g.side hl hw e hy

theorem Shoulder.inner_side (g : Shoulder C h l a b z F E f k)
    (ha : |a| ≤ 10) (hb : |b| ≤ 10) (hc : 0 ≤ C*h)
    (hd : C*h ≤ H/10^10) (hs : C^4*h^2 ≤ H^2/10^16)
    (hx : ‖stereo x-f.base‖ < l) (hr : ‖stereo x-f.base‖ ≤ H/10^10)
    (hh : 0 < H) (e : Bool) (hu : H^2/10^16 < sign e (f.score b (stereo x))) :
    x ∈ interior (face e F E) := by
  have hn := (stereo_continuous.sub (continuous_const (y := f.base))).norm
  have ht : ‖stereo x-f.base‖ < 2*H/10^10 := by linarith only [hr,hh]
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [hn.continuousAt.eventually (gt_mem_nhds hx),
    hn.continuousAt.eventually (gt_mem_nhds ht),
    (sign_continuous e f b).continuousAt.eventually (lt_mem_nhds hu)] with y hy hl hw
  change H^2/10^16 < sign e (f.score b (stereo y)) at hw
  rcases le_or_gt ‖stereo y-f.base‖ (C*h) with hv|hv
  · exact g.middle hv e (hs.trans_lt hw)
  apply g.side hy hv e
  unfold profile
  split
  · have hp := g.supports.gap ha hb hc (stereo_unit y)
    rw [← sign_bound e] at hp
    have hl' : ‖stereo y-f.base‖ < 2*H/10^10 := hl
    have h₁ := pow_le_pow_left₀ (norm_nonneg _) hl'.le 2
    have h₂ := mul_le_mul hd hl'.le (norm_nonneg _) (hc.trans hd)
    linarith only [hw,(abs_le.mp hp).1,h₁,h₂,sq_nonneg H]
  exact (by positivity : 0 ≤ H^2/10^16).trans_lt hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal
end
