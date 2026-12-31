module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Wing.Collar.Edge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The radial cut is a chart for opening through both ends.
Two points on the normal line witness the nonempty regions required
for the duality argument. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Wing.Collar

open Set Real Metric Biarc
open Strong.Opening (Chart inset)
open Refined.Cell (Seam)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open scoped RealInnerProductSpace

variable {f : Frame} {p : ℝ × ℝ} {z : ℂ} {w l b r : ℝ}

theorem short_norm (hr : r ≤ 1) (hz : radius z < r) : ‖z‖ < 2*r :=
  Strong.Hinge.axial_bound (Pivot.axis 0) hr hz

theorem exists_radius (hr : r ∈ Ioc (0:ℝ) 1) :
    ∃ a ∈ Icc r (2*r), radius (a:ℂ) = r := by
  have hc := (radius_lip.continuous.comp Complex.continuous_ofReal).continuousOn
    (s := Icc r (2*r))
  refine intermediate_value_Icc (show r ≤ 2*r by linarith only [hr.1]) hc ?_
  refine ⟨(radius_le _).trans_eq ?_,le_of_not_gt fun hh => ?_⟩
  · rw [Complex.norm_real,Real.norm_of_nonneg hr.1.le]
  have hh' := short_norm hr.2 (z := ((2*r:ℝ):ℂ)) hh
  rw [Complex.norm_real,Real.norm_of_nonneg (mul_nonneg zero_le_two hr.1.le)] at hh'
  exact (lt_irrefl _ hh')

theorem radius_neg (z : ℂ) : radius (-z) = radius z := by
  have hn (x : ℂ) : 0 ≤ radius x := norm_nonneg _
  rw [← sq_eq_sq₀ (hn _) (hn _),radius_sq,radius_sq,norm_neg]

theorem minus_point (hf : f.base = north) (hg : f.normal = triple 0 1 0)
    (hr : r ∈ Ioc (0:ℝ) (1/100)) :
    ∃ z, radius z = r ∧ ∀ a : ℝ, |a| ≤ 11 → 0 < f.score a (stereo z) := by
  obtain ⟨x,hx,he⟩ := exists_radius ⟨hr.1,hr.2.trans (by norm_num)⟩
  have hp : 0 < x := hr.1.trans_le hx.1
  have hh : ⟪f.normal,stereo (-(x:ℂ))⟫ ≤ -(r/2) := by
    rw [hg,stereo_inner,triple_zero,triple_one,triple_two,Complex.neg_re,Complex.ofReal_re,
      norm_neg,Complex.norm_real,Real.norm_of_nonneg hp.le,div_le_iff₀ (by positivity)]
    have hl : x^2 ≤ 1 := pow_le_one₀ hp.le (by linarith only [hx.2,hr.2])
    linarith only [mul_le_mul_of_nonneg_left hl hr.1.le,hx.1,hr.1]
  have ht := (radius_neg _).trans he
  refine ⟨_,ht,fun a ha => ?_⟩
  rw [f.score_chord _ (stereo_unit _),hf,show ‖stereo (-(x:ℂ))-north‖ = r from ht]
  linarith only [hh,mul_le_mul_of_nonneg_right (abs_le.mp ha).1 (sq_nonneg r),
    mul_le_mul_of_nonneg_right hr.2 hr.1.le,hr.1]

theorem plus_point (hf : f.base = north) (hg : f.normal = triple 0 1 0)
    (hr : r ∈ Ioc (0:ℝ) (1/100)) :
    ∃ z, radius z = r ∧ ∀ a : ℝ, |a| ≤ 11 → f.score a (stereo z) ≤ 0 := by
  obtain ⟨x,hx,he⟩ := exists_radius ⟨hr.1,hr.2.trans (by norm_num)⟩
  have hp : 0 < x := hr.1.trans_le hx.1
  have hh : r/2 ≤ ⟪f.normal,stereo (x:ℂ)⟫ := by
    rw [hg,stereo_inner,triple_zero,triple_one,triple_two,Complex.ofReal_re,
      Complex.norm_real,Real.norm_of_nonneg hp.le,le_div_iff₀ (by positivity)]
    have hl : x^2 ≤ 1 := pow_le_one₀ hp.le (by linarith only [hx.2,hr.2])
    linarith only [mul_le_mul_of_nonneg_left hl hr.1.le,hx.1,hr.1]
  refine ⟨_,he,fun a ha => ?_⟩
  rw [f.score_chord _ (stereo_unit _),hf,show ‖stereo (x:ℂ)-north‖ = r from he]
  linarith only [hh,mul_le_mul_of_nonneg_right (abs_le.mp ha).2 (sq_nonneg r),
    mul_le_mul_of_nonneg_right hr.2 hr.1.le,hr.1]

namespace Room

variable (h : Room w l b) (hf : f.base = north) (hg : f.normal = triple 0 1 0)
    (hp : |p.1| ≤ 10 ∧ |p.2| ≤ 10)
include h

theorem central : center w l ∈ Ioc (0:ℝ) (1/100) := by
  unfold center
  constructor <;> linarith only [h.length.1,h.length.2,h.scale.1,h.scale.2]

theorem shifted {a s : ℝ} (ha : |a| ≤ 10) (hs : s ∈ Icc 0 b) :
    |a-shift w s| ≤ 11 :=
  (abs_sub _ _).trans (by rw [abs_of_nonneg (h.shift_bound hs).1]; linarith only [ha,(h.shift_bound hs).2])

theorem bounded {p : ℝ × ℝ} {f : Frame} :
    Bornology.IsBounded (inset (shell f p w l) 0) := by
  refine (isBounded_ball (x := (0:ℂ)) (r := 2*w)).subset fun z hz => ?_
  exact mem_ball_zero_iff.mpr (short_norm (h.scale.2.trans (by norm_num))
    (h.near (le_of_lt hz)).2)

theorem local_bound (hz : cut w l b z ≤ 120*b) : ‖z‖ ≤ 48 := by
  have hh : offset w l z < l/10 := lt_of_not_ge (fun h' => hz.not_gt (h.high h'))
  unfold offset center at hh
  have hi : radius z < w := by linarith only [hh,h.length.1]
  exact (short_norm (h.scale.2.trans (by norm_num)) hi).le.trans (by linarith only [h.scale.2])

include hf hg hp

theorem inside_point : ∃ z, b < shell f p w l z ∧ 8*b ≤ |cut w l b z| := by
  have hi : center w l+l/8 ∈ Ioc (0:ℝ) (1/100) := by
    unfold center
    constructor <;> linarith only [h.length.1,h.length.2,h.scale.1,h.scale.2]
  obtain ⟨z,hz,he⟩ := minus_point hf hg hi
  have ho : offset w l z = l/8 := by rw [offset,hz,add_sub_cancel_left]
  have ht {a : ℝ} (ha : |a| ≤ 10) : b < depth w a z := by
    have hn : w/4 ≤ radius z := by
      unfold center at hz
      linarith only [hz,h.length.2,h.scale.1,h.length.1]
    exact (depth_iff hf hg h.scale.1 hn a b).mpr (he _ (h.shifted ha ⟨h.pos.le,le_rfl⟩))
  refine ⟨z,lt_min ?_ (lt_max_of_lt_left (lt_min (ht hp.1) (ht hp.2))),?_⟩
  · rw [ho,abs_of_pos (div_pos h.length.1 (by norm_num : (0:ℝ) < 8))]
    linarith only [h.thin,h.pos]
  exact le_trans (by linarith only [h.high (show l/10 ≤ offset w l z by
    linarith only [ho,h.length.1]),h.pos]) (le_abs_self _)

theorem outside_point : ∃ z, shell f p w l z ≤ 0 ∧ |cut w l b z| < 110*b := by
  obtain ⟨z,hz,he⟩ := plus_point hf hg h.central
  have ho : offset w l z = 0 := by rw [offset,hz,sub_self]
  have ht {a : ℝ} (ha : |a| ≤ 10) : depth w a z ≤ 0 := by
    have hn : w/4 ≤ radius z := by
      unfold center at hz
      linarith only [hz,h.length.2,h.scale.1]
    exact le_of_not_gt fun hh => (he _ (h.shifted ha ⟨le_rfl,h.pos.le⟩)).not_gt
      ((depth_iff hf hg h.scale.1 hn a 0).mp hh)
  exact ⟨z,min_le_of_right_le (max_le (min_le_of_left_le (ht hp.1))
    (max_le (min_le_of_right_le (ht hp.1)) (min_le_of_right_le (ht hp.2)))),
    h.room (by rw [ho,abs_zero]; linarith only [h.length.1])⟩

theorem chart {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} (m : Seamless (planeNet G.net)) (hr : Corner.Rotations G ξ) :
    Chart (planeNet G.net) (shell f p w l) (cut w l b) 48 b :=
  ⟨h.pos,shell_lip h.scale.1 _ _ _,h.lip,h.bounded,fun _ => h.local_bound,h.inside_point hf hg hp,
    h.outside_point hf hg hp,fun _ hs => h.shell_rim m hr hf hg p hs.1.le,
    fun _ hs => h.cut_rim m hr hs.1⟩

end Room

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Wing.Collar
end
