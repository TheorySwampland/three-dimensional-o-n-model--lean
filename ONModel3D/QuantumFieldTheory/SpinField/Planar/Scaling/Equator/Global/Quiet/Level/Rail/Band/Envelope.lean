module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Rail.Band.Side
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The limiting latitude is unchanged by longitude. In a pair
of frames at distance at most d, the discrepancy between the
outer and inner left supports is absorbed by the curvature gap
unless both points are close to the new center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Rail.Band

open Real Set Biarc Wing Tip
open scoped RealInnerProductSpace

variable {e θ r h d q w : ℝ} {y : Space} {z : ℂ}

namespace Plan

variable (p : Plan e θ r h d q w)
include p

theorem transfer (hy : ‖y‖ = 1) :
    p.old.score (8) y - p.fresh.score (high e θ r).1 y ≥
      7/2*‖y-p.old.base‖^2-3*‖y-p.fresh.base‖^2 ∧
    p.fresh.score (low e θ r).1 y - p.old.score (-8) y ≥
      7/2*‖y-p.old.base‖^2-3*‖y-p.fresh.base‖^2 := by
  have he := p.left_eq y
  have hh := abs_le.mp (left_bend p.sign p.angle p.radius)
  change p.old.score 8 y - p.fresh.score ((bends e θ r).1+6) y ≥ _ ∧
    p.fresh.score ((bends e θ r).1 + -6) y - p.old.score (-8) y ≥ _
  simp only [Frame.score_chord _ _ hy] at he ⊢
  constructor <;> linarith only [he,sq_nonneg ‖y-p.old.base‖,
    mul_le_mul_of_nonneg_right hh.1 (sq_nonneg ‖y-p.old.base‖),
    mul_le_mul_of_nonneg_right hh.2 (sq_nonneg ‖y-p.old.base‖)]

theorem close (hs : 7/2*‖y-p.old.base‖^2 ≤ 3*‖y-p.fresh.base‖^2) :
    ‖y-p.fresh.base‖ ≤ 20*d := by
  have hd := norm_sub_le_norm_sub_add_norm_sub y p.old.base p.fresh.base
  rw [norm_sub_rev p.old.base] at hd
  have hi : ‖y-p.fresh.base‖ ≤ ‖y-p.old.base‖+d := by linarith only [hd,p.distance]
  by_contra! ht
  have hh : 19*‖y-p.fresh.base‖ ≤ 20*‖y-p.old.base‖ := by linarith only [hi,ht]
  linarith only [pow_le_pow_left₀ (by positivity) hh 2,hs,
    sq_pos_of_pos (lt_trans (mul_pos (by norm_num) p.time.1) ht)]

theorem short (hz : ‖y-p.fresh.base‖ ≤ 20*d) :
    ‖y-p.fresh.base‖ < w/8 ∧ 10*‖y-p.fresh.base‖^2 < thick d q := by
  have hi := pow_le_pow_left₀ (norm_nonneg _) hz 2
  exact ⟨by linarith only [hz,p.time.2,p.span,p.length],
    by linarith only [hi,p.clearance,sq_pos_of_pos p.time.1]⟩

theorem low_transfer (hy : ‖y‖ = 1) (hn : 0 < p.old.score (-8) y)
    (hs : p.fresh.score (low e θ r).1 y ≤ 0) :
    ‖y-p.fresh.base‖ < w/8 ∧ -(thick d q)/2 < p.fresh.score (low e θ r).1 y := by
  have he := (p.transfer hy).2
  have hi := p.short (p.close (by linarith only [he,hn,hs]
    : 7/2*‖y-p.old.base‖^2 ≤ 3*‖y-p.fresh.base‖^2))
  exact ⟨hi.1,by linarith only [hi.2,he,hn,sq_nonneg ‖y-p.old.base‖,sq_nonneg ‖y-p.fresh.base‖]⟩

theorem high_transfer (hz : z ∈ p.fresh.lower (high e θ r) w (thick d q))
    (ht : coord p.fresh (stereo z) ≤ 0) : 0 < p.old.score 8 (stereo z) := by
  have he := (p.transfer (stereo_unit z)).1
  have hs := p.fresh.panel_depth (show stereo z ∈ p.fresh.panel (high e θ r) 0 from hz.1.2)
  unfold coord at ht
  unfold Frame.depth at hs
  rw [ite_eq_left ht] at hs
  by_contra! hn
  have hi := p.short (p.close (by linarith only [he,hn,hs]
    : 7/2*‖stereo z-p.old.base‖^2 ≤ 3*‖stereo z-p.fresh.base‖^2))
  have hu := p.fresh.panel_depth (show stereo z ∈ p.fresh.panel (high e θ r) (thick d q)
    from hz.2.resolve_left fun hh => hi.1.not_ge (le_of_lt hh))
  unfold Frame.depth at hu
  rw [ite_eq_left ht] at hu
  linarith only [hi.2,he,hn,hu,sq_nonneg ‖stereo z-p.old.base‖,sq_nonneg ‖stereo z-p.fresh.base‖]

end Plan

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Rail.Band
end
