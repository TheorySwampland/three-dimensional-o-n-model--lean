module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Tip.Sector
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A point in the last addition has both small horizontal speed
and small normal displacement. At the new longitude the first cap
and the adjacent latitude give the same order of displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Tip

open Real Set Biarc
open Refined.Latitude (belt widths sin_pos_belt)
open scoped RealInnerProductSpace

structure Gain (θ r d u : ℝ) (y : Space) : Prop where
  angle : θ ∈ belt
  radius : r ∈ widths
  step : d ∈ Ioc 0 u
  short : u ≤ 1/100
  unit : ‖y‖ = 1
  near : -y 2 ≤ u
  before : altitude θ 0 y ≤ cos r
  added : ∃ s ∈ Ico (-d) 0, cos r < altitude θ s y

variable {θ r e s h d u w : ℝ} {y : Space} {z : ℂ}

theorem gain_of_front (ht : θ ∈ belt) (hr : r ∈ widths)
    (hd : d ∈ Ioc 0 u) (hu : u ≤ 1/100) (hh : 0 ≤ h)
    (hz : z ∈ tube (θ,r) (-d) h) (hn : z ∉ front (θ,r) h d u) :
    Gain θ r d u (stereo z) := by
  have hb : z ∉ tube (θ,r) 0 h := fun h₀ => hn (.inl h₀)
  rw [mem_tube_altitude ht hr] at hb
  obtain ⟨s,hs,hi⟩ := (mem_tube_altitude ht hr).mp hz
  exact ⟨ht,hr,hd,hu,stereo_unit _,le_of_not_gt (fun h₀ => hn (.inr ⟨hz,h₀⟩)),
    le_of_not_gt (fun h₀ => hb ⟨0,⟨le_rfl,hh⟩,h₀⟩),
    s,⟨hs.1,lt_of_not_ge (fun h₀ => hb ⟨s,⟨h₀,hs.2⟩,hi⟩)⟩,hi⟩

theorem altitude_high (ht : θ ∈ belt) (hr : r ∈ widths) (hy : ‖y‖ = 1)
    (ha : cos r < altitude θ s y) : 3/4 < east s y := by
  have hc := (belt_bounds ht).1
  have hb : cos θ * y 0 ≤ 1/50 := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) ((component y 0).trans_eq hy)).trans hc
  have hn : 0 < east s y := by
    by_contra! h
    unfold altitude at ha
    linarith only [ha,hb,(radius_bounds hr).2.2,
      mul_nonpos_of_nonneg_of_nonpos (sin_pos_belt ht).le h]
  unfold altitude at ha
  linarith only [ha,hb,(radius_bounds hr).2.2,mul_le_of_le_one_left hn.le (sin_le_one θ)]

namespace Gain

variable (g : Gain θ r d u y)
include g

theorem pos : 0 < u := g.step.1.trans_le g.step.2

theorem trig (hs : s ∈ Icc (-d) 0) :
    1/2 ≤ cos s ∧ 0 ≤ -sin s ∧ -sin s ≤ d := by
  have hl : 0 ≤ -s := neg_nonneg.mpr hs.2
  have hu : -s ≤ d := by linarith only [hs.1]
  have hh := hu.trans (g.step.2.trans g.short)
  have hc := one_sub_sq_div_two_le_cos (x := -s)
  rw [cos_neg] at hc
  rw [← sin_neg]
  exact ⟨by linarith only [hc,pow_le_pow_left₀ hl hh 2],
    sin_nonneg_of_nonneg_of_le_pi hl (by linarith only [hh,pi_gt_three]),(sin_le hl).trans hu⟩

theorem along : 1/2 ≤ y 1 := by
  obtain ⟨s,hs,ha⟩ := g.added
  obtain ⟨hc,hn,hl⟩ := g.trig ⟨hs.1,hs.2.le⟩
  have hi := altitude_high g.angle g.radius g.unit ha
  have ht := mul_le_mul_of_nonneg_left g.near hn
  have hu := mul_le_mul (hl.trans (g.step.2.trans g.short)) g.short g.pos.le (by norm_num)
  unfold east at hi
  by_contra! h
  have hh : 0 < cos s := by linarith only [hc]
  linarith only [hi,ht,hu,mul_lt_mul_of_pos_left h hh,cos_le_one s]

theorem across : 0 < -y 2 := by
  obtain ⟨s,hs,ha⟩ := g.added
  have hh : east 0 y < east s y := (mul_lt_mul_iff_right₀ (sin_pos_belt g.angle)).mp
    (lt_of_add_lt_add_left (g.before.trans_lt ha))
  obtain ⟨-,hn,-⟩ := g.trig ⟨hs.1,hs.2.le⟩
  by_contra! h
  have hy : 0 ≤ y 1 := by linarith only [g.along]
  simp only [east,cos_zero,sin_zero] at hh
  linarith only [hh,mul_nonpos_of_nonneg_of_nonpos hn h,
    mul_le_of_le_one_left hy (cos_le_one s)]

theorem rise (hs : s ∈ Icc (-d) 0) : altitude θ s y ≤ altitude θ 0 y + d*u := by
  obtain ⟨-,hn,hl⟩ := g.trig hs
  have hi := mul_le_mul hl g.near g.across.le g.step.1.le
  have hy : 0 ≤ y 1 := by linarith only [g.along]
  have he : east s y ≤ east 0 y + d*u := by
    simp only [east,cos_zero,sin_zero]
    linarith only [hi,mul_le_of_le_one_left hy (cos_le_one s)]
  have hh := mul_le_mul_of_nonneg_left he (sin_pos_belt g.angle).le
  unfold altitude
  linarith only [hh,mul_le_of_le_one_left (mul_nonneg g.step.1.le g.pos.le) (sin_le_one θ)]

theorem deficit : cos r - d*u < altitude θ 0 y := by
  obtain ⟨s,hs,ha⟩ := g.added
  linarith only [ha,g.rise ⟨hs.1,hs.2.le⟩]

theorem transverse : northward (-d) y ≤ d := by
  obtain ⟨hc,hn,hl⟩ := g.trig (s := -d) ⟨le_rfl,neg_nonpos.mpr g.step.1.le⟩
  have hy : y 2 ≤ 0 := by linarith only [g.across]
  have hh : 0 ≤ cos (-d) := by linarith only [hc]
  unfold northward
  linarith only [mul_nonpos_of_nonneg_of_nonpos hh hy,hl,
    mul_le_of_le_one_right hn ((le_abs_self _).trans ((component y 1).trans_eq g.unit))]

theorem gap (he : e^2 = 1) (hk : |latitudeGap e θ r y| ≤ 1/100)
    (hx : 0 ≤ east (-d) y) (hv : 0 ≤ northward (-d) y) :
    latitudeGap e θ r y < 10*d*u := by
  have ha := g.rise (s := -d) ⟨le_rfl,neg_nonpos.mpr g.step.1.le⟩
  have hh : altitude θ (-d) y - cos r ≤ d*u := by linarith only [ha,g.before]
  obtain ⟨hp,hu⟩ := factor_bounds g.angle g.radius g.unit hx
  have ht := (mul_le_mul_of_nonneg_left hh hp.le).trans
    (mul_le_mul_of_nonneg_right hu (mul_nonneg g.step.1.le g.pos.le))
  have hs : sin θ ^ 2 ≤ 1 := by
    linarith only [sin_sq_add_cos_sq θ,sq_nonneg (cos θ)]
  have hv' := mul_le_mul g.transverse (g.transverse.trans g.step.2) hv g.step.1.le
  have hw := mul_le_mul_of_nonneg_right hs (sq_nonneg (northward (-d) y))
  by_contra! hn
  have hm : 0 ≤ latitudeGap e θ r y := (mul_nonneg
    (mul_nonneg (by norm_num) g.step.1.le) g.pos.le).trans hn
  have hi := mul_le_mul_of_nonneg_left (latitude_room g.angle g.radius hk).le hm
  rw [latitude_product he g.unit θ r (-d)] at hi
  linarith only [hi,ht,hv',hw,hn,mul_pos g.step.1 g.pos]

theorem depth (he : e^2 = 1) (hw : w ≤ 1/100)
    (ha : ‖y - (seamFrame he (θ+e*r) (-d)).base‖ ≤ w) :
    (seamFrame he (θ+e*r) (-d)).depth (bends e θ r) y < 20*d*u := by
  have hs := (seam_bounds he g.angle g.radius).2
  obtain ⟨hz,hx,-⟩ := seam_window he g.unit hs hw (s := -d) ha
  have hp := mul_pos g.step.1 g.pos
  simp only [Frame.depth,seam_tangent,neg_nonpos]
  split
  next hv =>
    have hk := g.gap he (latitude_gap_small he (hz.trans hw)) (by linarith only [hx]) hv
    have hh : 0 < sin (θ+e*r) := by linarith only [hs]
    simp only [bends,seam_left he _ _ _ hh.ne']
    rw [div_lt_iff₀ hh]
    unfold latitudeGap at hk
    linarith only [hk,hp,mul_le_mul_of_nonneg_left hs hp.le]
  next =>
    have hh := (radius_bounds g.radius).1
    have hr : 0 < sin r := by linarith only [hh]
    simp only [bends,seam_right he _ _ _ _ hr.ne']
    rw [div_lt_iff₀ hr]
    have hi := g.rise (s := -d) ⟨le_rfl,neg_nonpos.mpr g.step.1.le⟩
    linarith only [hi,g.before,hp,mul_le_mul_of_nonneg_left hh hp.le]

end Gain
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Tip
end
