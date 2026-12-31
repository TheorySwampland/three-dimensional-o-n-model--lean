module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Rail.Band.Admission
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The order of the old and new meridians determines which
support is tested in a fresh frame. In the small sector where
they disagree both tangent coordinates are short. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Rail.Band

open Real Set Biarc Wing Tip
open scoped RealInnerProductSpace

def low (e θ r : ℝ) := Rail.pair e (-6) (θ,r)
def high (e θ r : ℝ) := Rail.pair e 6 (θ,r)

namespace Plan

variable {e θ r h d q w : ℝ} {z : ℂ} (p : Plan e θ r h d q w)
include p

theorem positive : 0 < thick d q :=
  mul_pos (mul_pos (by norm_num) p.time.1) p.length

theorem clearance : 10^6*d^2 ≤ thick d q := by
  unfold thick
  linarith only [mul_le_mul_of_nonneg_left p.time.2 p.time.1.le,sq_nonneg d]

theorem right (hz : z ∈ p.old.disk (4*w)) (ht : 0 < coord p.fresh (stereo z)) :
    z ∈ gate p.old 0 := by
  have hh := (seam_window p.sign (stereo_unit z) (seam_bounds p.sign p.angle p.radius).2
    le_rfl (p.old_side hz)).2.1
  simp only [east,cos_zero,sin_zero,one_mul,zero_mul,add_zero] at hh
  have hd : d < 1 := by linarith only [p.time.2,p.span,p.size]
  have hp := sin_pos_of_pos_of_lt_pi p.time.1 (hd.trans (by linarith only [pi_gt_three]))
  have hc : 0 ≤ cos d := by
    linarith only [one_sub_sq_div_two_le_cos (x := d),pow_le_one₀ p.time.1.le hd.le (n := 2)]
  change coord p.old (stereo z) < 0
  rw [p.axis,along,neg_neg]
  rw [p.direct,northward,cos_neg,sin_neg] at ht
  by_contra! he
  linarith only [ht,mul_nonneg hc he,mul_pos hp (by linarith only [hh] : 0 < stereo z 1)]

theorem short_sector (hg : z ∈ gate p.old 0) (ht : coord p.fresh (stereo z) ≤ 0) :
    along (stereo z) ≤ 2*d ∧ |coord p.fresh (stereo z)| ≤ 2*d := by
  change coord p.old (stereo z) < 0 at hg
  rw [p.axis,neg_neg_iff_pos] at hg
  rw [abs_of_nonpos ht]
  constructor <;> linarith only [hg,ht,(abs_le.mp (p.shifted (stereo_unit z))).1]

theorem on_right (hz : q < along (stereo z)) : 0 < coord p.fresh (stereo z) := by
  linarith only [hz,(abs_le.mp (p.shifted (stereo_unit z))).1,p.time.2,p.length]

theorem low_order : (low e θ r).1 ≤ bend r := by
  change (bends e θ r).1 + -6 ≤ _
  linarith only [(abs_le.mp (left_bend p.sign p.angle p.radius)).2,(right_bend p.radius).1]

theorem high_order : bend r ≤ (high e θ r).1 := by
  change _ ≤ (bends e θ r).1+6
  linarith only [(abs_le.mp (left_bend p.sign p.angle p.radius)).1,(right_bend p.radius).2]

theorem low_bound : |(low e θ r).1| ≤ 11 := by
  change |(bends e θ r).1 + -6| ≤ _
  exact abs_le.mpr (by constructor <;> linarith only [(abs_le.mp
    (left_bend p.sign p.angle p.radius)).1,(abs_le.mp (left_bend p.sign p.angle p.radius)).2])

theorem high_bound : |(high e θ r).1| ≤ 11 := by
  change |(bends e θ r).1 + 6| ≤ _
  exact abs_le.mpr (by constructor <;> linarith only [(abs_le.mp
    (left_bend p.sign p.angle p.radius)).1,(abs_le.mp (left_bend p.sign p.angle p.radius)).2])

theorem bend_bound : |bend r| ≤ 11 :=
  (bends_core p.sign p.angle p.radius).2.1.trans (by norm_num)

end Plan

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Rail.Band
end
