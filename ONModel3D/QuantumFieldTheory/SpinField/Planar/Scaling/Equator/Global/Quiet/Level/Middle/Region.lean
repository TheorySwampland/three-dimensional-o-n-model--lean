module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Middle.Pass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Middle.Margins
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Every added point lies in a narrow angular sector on the
moving side. On this sector a small increase of curvature at the
old contact covers the entire addition. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Middle

open Set Real Biarc Tip Wing
open Refined.Latitude (belt widths sin_pos_belt)
open scoped RealInnerProductSpace
open scoped Classical

namespace Pass

variable {a : Axis} {θ r q w t u h d L k : ℝ} {z : ℂ} (p : Pass a θ r q w t u h d L k)
include p

local notation "f" => a.old θ r
local notation "g" => a.frame θ r k
local notation "Y" => stereo z
local notation "P" => view θ r q h d t
local notation "U" => view θ r q h d u
local notation "X" => new θ r q h d t u
local notation "s₀" => bend r
local notation "b₀" => Frame.width w (L*d)

theorem old_cap (hf : z ∈ (f).disk (4*w)) :
    z ∈ tube (θ,r) 0 h ↔ 0 < (f).score s₀ Y :=
  p.loc.local_cap hf (by rw [abs_zero]; exact div_nonneg p.loc.positive.le (by norm_num))
    p.short le_rfl

theorem cap (hf : z ∈ (f).disk (4*w)) (hk : k ≤ 0) :
    z ∈ tube (θ,r) k h ↔ 0 < (g).score s₀ Y :=
  p.loc.local_cap hf (p.speed.trans (by linarith only [p.step.slow_width,p.loc.narrow,p.loc.wide]))
    p.short hk

theorem inner (hz : z ∈ X) : ‖Y-(g).base‖ < w/4 := by
  have h := (a.drift θ r k).trans p.speed
  rw [norm_sub_rev] at h
  exact (norm_sub_le_norm_sub_add_norm_sub _ (f).base _).trans_lt
    (by linarith only [h,p.near hz,p.step.slow_width,p.step.time])

theorem inside (hz : z ∈ X) : z ∈ (g).disk (2*w) :=
  show ‖Y-(g).base‖ < 2*w by linarith only [p.inner hz,p.loc.wide]

theorem contained (hz : z ∈ (g).disk (2*w)) : z ∈ (f).disk (4*w) :=
  p.loc.in_disk p.step p.speed hz

theorem outside (hz : z ∈ P ∪ X) (hn : z ∉ tube (θ,r) 0 h) :
    Band θ r d Y ∧ meridianNormal θ Y ≤ t+stride q w := by
  rcases hz with hz|hz
  · have hv := hz.resolve_left hn
    exact ⟨band_of_added p.loc.angle p.loc.radius p.time p.short.1 hv.1.1 hn,
      hv.2.2.le.trans (le_add_of_nonneg_right p.loc.inc.le)⟩
  exact ⟨(p.added hz).1,(p.added hz).2.2.2.le.trans p.len⟩

theorem beyond (hf : z ∈ (f).disk (4*w)) (hz : z ∈ P ∪ X) (hn : z ∉ tube (θ,r) 0 h) :
    coord f Y < -(stride q w/2) ∧ 0 < coord g Y := by
  obtain ⟨b,hb⟩ := p.outside hz hn
  have hi := p.loc.ahead p.step b hf hb
  exact ⟨hi,by linarith only [hi,
    (abs_le.mp ((a.tangent_error θ r k b.unit).trans p.speed)).1,
    p.step.slow_stride,p.step.time]⟩

theorem moving (hz : z ∈ X) : z ∈ gate f 0 := by
  have hn : z ∉ tube (θ,r) 0 h := fun hi => hz.2 (subset_closure (.inl hi))
  exact (p.beyond (p.contained (p.inside hz)) (.inr hz) hn).1.trans
    (neg_neg_of_pos (half_pos p.loc.inc))

theorem increase (hf : z ∈ (f).disk (4*w)) (hz : z ∈ P ∪ X) :
    0 < (f).score (s₀+L*d) Y := by
  have hi : 0 < L*d := mul_pos p.step.slope p.step.time
  by_cases hn : z ∈ tube (θ,r) 0 h
  · exact ((p.old_cap hf).mp hn).trans_le
      (Pivot.Tent.score_order _ (le_add_of_nonneg_right hi.le) (stereo_unit _))
  have hc := (p.beyond hf hz hn).1
  have ht := abs_real_inner_le_norm (f).tangent (Y-(f).base)
  rw [inner_sub_right,Frame.tb,sub_zero,Frame.norm_tangent,one_mul,← coord] at ht
  have hm : stride q w/2 ≤ ‖Y-(f).base‖ :=
    (by linarith only [hc] : stride q w/2 ≤ -coord f Y).trans ((neg_le_abs _).trans ht)
  have he : -3*d < (f).score s₀ Y := by
    change -3*d < (a.frame θ r 0).score s₀ Y
    rw [a.axis_score _ _ _ _ p.loc.sin_pos.ne',lt_div_iff₀ p.loc.sin_pos]
    linarith only [(p.outside hz hn).1.high,p.step.time,
      mul_le_mul_of_nonneg_left (radius_bounds p.loc.radius).1 p.step.time.le]
  rw [Frame.score_chord _ _ (stereo_unit _)] at he ⊢
  have hh := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (half_pos p.loc.inc).le hm 2) hi.le
  linarith only [hh,he,p.step.reserve,p.step.time]

end Pass

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Middle
end
