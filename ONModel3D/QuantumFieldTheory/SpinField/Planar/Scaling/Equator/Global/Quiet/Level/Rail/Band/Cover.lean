module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Rail.Band.Outer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-! An uncovered gain in the contact disk lies near the correct
one of the two contacts. Its actual depth controls the strict
lower support and the positive side of the upper support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Rail.Band

open Real Set Biarc Wing Tip
open Refined.Latitude (sin_pos_belt)
open Pivot.Tent (score_order)
open scoped RealInnerProductSpace

namespace Plan

variable {e θ r h d q w u : ℝ} {z : ℂ} (p : Plan e θ r h d q w)
include p

theorem hemisphere (hz : z ∈ p.fresh.disk (2*w)) :
    0 ≤ e*meridianNormal θ (stereo z) := by
  have h₀ := (component (stereo z-p.fresh.base) 0).trans (le_of_lt hz)
  change |stereo z 0-cos (θ+e*r)| ≤ 2*w at h₀
  have hk := latitude_gap_small p.sign (h₀.trans (by linarith only [p.size]))
  have ha : e*cos (θ+e*r) = e*cos θ*cos r-sin θ*sin r := by
    rw [cos_add,signed_sin p.sign,signed_cos p.sign]
    linear_combination -sin θ*sin r * p.sign
  have hb : |e*cos θ| ≤ 1/50 := by
    rw [abs_mul,show |e| = 1 by
      rcases sq_eq_one_iff.mp p.sign with h|h <;> simp [h],one_mul]
    exact (belt_bounds p.angle).1
  have hv : |e*cos θ*stereo z 1| ≤ 1/50 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) ((component _ 1).trans_eq (stereo_unit z))).trans hb
  have hq' : |e*cos θ*cos r| ≤ 1/50 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans hb
  have hm : e * stereo z 0 ≤ -(1/4:ℝ) := by
    unfold latitudeGap at hk
    linarith only [(abs_le.mp hk).2,ha,(abs_le.mp hq').2,
      mul_le_mul (belt_bounds p.angle).2 (radius_bounds p.radius).1 (by norm_num)
        (sin_pos_belt p.angle).le]
  unfold meridianNormal
  linarith only [(abs_le.mp hv).1,mul_le_mul_of_nonneg_left hm (sin_pos_belt p.angle).le,
    (belt_bounds p.angle).2]

theorem close_gain (hz : z ∈ p.fresh.disk (2*w)) (g : Gain θ r d u (stereo z)) :
    ‖stereo z-p.fresh.base‖ < 4*u := g.near_contact p.sign (p.hemisphere hz)

theorem captured {c : ℝ}
    (hz : z ∈ p.fresh.lower (Rail.pair e c (θ,r)) w (thick d q))
    (ht : 0 < p.fresh.score (bend r) (stereo z))
    (hh : p.fresh.depth (Rail.pair e c (θ,r)) (stereo z) ≤
      p.fresh.depth (bends e θ r) (stereo z)) :
    z ∈ front (θ,r) h d (2*q) := by
  by_contra hn
  have hg := gain_of_front p.angle p.radius
    (show d ∈ Ioc (0:ℝ) (2*q) from ⟨p.time.1,by linarith only [p.time.2,p.length]⟩)
    (by linarith only [p.span,p.size]) p.arc.1 (p.into_new ht) hn
  have hd := p.close_gain hz.1.1 hg
  have hr : ‖stereo z-p.fresh.base‖ ≤ 2*w := le_of_lt hz.1.1
  have hi : p.fresh.depth (bends e θ r) (stereo z) < 20*d*(2*q) :=
    hg.depth p.sign (by linarith only [p.size] : 2*w ≤ 1/100) hr
  rcases hz.2 with hx|hx
  · linarith only [hd,p.span,p.length,show w/8 < ‖stereo z-p.fresh.base‖ from hx]
  have hc := p.fresh.panel_depth (show stereo z ∈ p.fresh.panel (Rail.pair e c (θ,r))
    (thick d q) from hx)
  unfold thick at hc
  linarith only [hc,hh,hi,mul_pos p.time.1 p.length]

theorem low_before :
    p.fresh.lower (low e θ r) w (thick d q) ⊆ front (θ,r) h d (2*q) := by
  intro z hz
  have hs := p.fresh.panel_depth (show stereo z ∈ p.fresh.panel (low e θ r) 0 from hz.1.2)
  refine p.captured (c := -6) hz ?_ ?_
  · unfold Frame.depth at hs
    split at hs
    · exact hs.trans_le (score_order _ p.low_order (stereo_unit z))
    exact hs
  unfold Frame.depth
  split
  · exact score_order _ (add_le_of_nonpos_right (by norm_num : (-6:ℝ) ≤ 0)) (stereo_unit z)
  exact le_rfl

end Plan

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Rail.Band
end
