module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Rail.Band.Envelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Both exterior motions can be observed through the new
contact disk. The first comparison uses only the moving side
and the fixed lower support. The second uses the entire ring. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Rail.Band

open Real Set Biarc Wing Tip
open Pivot.Tent (score_order)
open scoped RealInnerProductSpace

namespace Plan

variable {e θ r h d q w : ℝ} {z : ℂ} (p : Plan e θ r h d q w)
include p

theorem low_upper (hz : z ∈ p.fresh.disk (2*w))
    (hh : 0 < p.fresh.score (low e θ r).1 (stereo z) ∨
      (‖stereo z-p.fresh.base‖ < w/8 ∧
        -(thick d q)/2 < p.fresh.score (low e θ r).1 (stereo z))) :
    z ∈ p.fresh.upper (low e θ r) w (thick d q) := by
  have hi : p.fresh.score (low e θ r).1 (stereo z) ≤
      p.fresh.score (low e θ r).2 (stereo z) := score_order _ p.low_order (stereo_unit z)
  refine ⟨hz,?_⟩
  rcases hh with hh|hh
  · exact .inl (.inl ⟨hh,hh.trans_le hi⟩)
  have hu : -(thick d q) < p.fresh.score (low e θ r).1 (stereo z) := by
    linarith only [hh.2,p.positive]
  exact .inr ⟨show ‖stereo z-p.fresh.base‖ < w/4 by linarith only [hh.1,p.span,p.length],
    .inl ⟨hu,hu.trans_le hi⟩⟩

theorem low_from_disk (hz : z ∈ p.fresh.disk (2*w))
    (hs : 0 < p.old.score (-8) (stereo z)) :
    z ∈ p.fresh.upper (low e θ r) w (thick d q) := by
  apply p.low_upper hz
  rcases lt_or_ge 0 (p.fresh.score (low e θ r).1 (stereo z)) with hv|hv
  · exact .inl hv
  exact .inr (p.low_transfer (stereo_unit z) hs hv)

theorem ring (hz : z ∈ p.fresh.disk (2*w)) (hs : witness θ r (stereo z)) :
    0 < p.fresh.score (bends e θ r).1 (stereo z) := by
  rw [← p.left_eq]
  exact p.old_below (p.nesting hz) hs

theorem high_ring (hz : z ∈ p.fresh.disk (2*w)) (hs : witness θ r (stereo z))
    (hd : coord p.fresh (stereo z) ≤ 0) :
    z ∈ p.fresh.upper (high e θ r) w (thick d q) := by
  refine ⟨hz,.inl ?_⟩
  apply (p.fresh.panel_iff p.high_bound p.bend_bound (stereo_unit z)
    ((le_of_lt hz).trans (by linarith only [p.size]))).mpr
  unfold coord at hd
  rw [Frame.depth,ite_eq_left hd]
  exact (p.ring hz hs).trans_le (score_order _ (le_add_of_nonneg_right (by norm_num
    : (0:ℝ) ≤ 6)) (stereo_unit z))

theorem low_sector (hz : z ∈ p.fresh.disk (2*w)) (hs : witness θ r (stereo z))
    (hg : z ∈ gate p.old 0) (hd : coord p.fresh (stereo z) ≤ 0) :
    z ∈ p.fresh.upper (low e θ r) w (thick d q) := by
  apply p.low_upper hz
  rcases lt_or_ge 0 (p.fresh.score (low e θ r).1 (stereo z)) with hv|hv
  · exact .inl hv
  right
  have ht := p.ring hz hs
  have hh : between p.fresh (low e θ r).1 (bends e θ r).1 (stereo z) := ⟨hv,ht⟩
  have hi := band_chord p.low_bound ((bends_core p.sign p.angle p.radius).1.trans
    (by norm_num)) (stereo_unit z) ((le_of_lt hz).trans (by linarith only [p.size])) hh
  have hu := p.short (show ‖stereo z-p.fresh.base‖ ≤ 20*d by
    linarith only [hi,(p.short_sector hg hd).2,p.time.1])
  refine ⟨hu.1,?_⟩
  change -(thick d q)/2 < p.fresh.score ((bends e θ r).1 + -6) (stereo z)
  rw [p.fresh.score_chord _ (stereo_unit z)] at ht ⊢
  linarith only [hu.2,ht,sq_nonneg ‖stereo z-p.fresh.base‖]

theorem upper_from_right (hz : z ∈ p.fresh.disk (2*w))
    (ht : 0 < coord p.fresh (stereo z)) (hu : z ∈ tube (θ,r) (-d) h)
    (c : ℝ) : z ∈ p.fresh.upper (Rail.pair e c (θ,r)) w (thick d q) :=
  ⟨hz,.inl (.inr (.inr ⟨ht,p.new_cap hz ht hu⟩))⟩

end Plan

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Rail.Band
end
