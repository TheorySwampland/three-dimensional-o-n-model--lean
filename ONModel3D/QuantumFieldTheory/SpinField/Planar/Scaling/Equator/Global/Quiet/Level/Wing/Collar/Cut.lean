module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Wing.Collar.Depth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Taper.Depth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A radial cut with two slopes. The central slope localizes the
unread strip at the microscopic scale. Its smaller outer slope
allows an entire endpoint frame inside the slit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Wing.Collar

open Real Metric Set Biarc
open Strong.Opening (lip_shift lip_abs)
open Strong.Taper (lip_opposite)
open Refined.Cell (Seam)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)

structure Room (w l b : ℝ) : Prop where
  scale : w ∈ Ioc (0:ℝ) (1/10^80)
  length : l ∈ Ioc (0:ℝ) (w/1000)
  pos : 0 < b
  narrow : 10^20*b ≤ l^2

def center (w l : ℝ) := w-l/3
def slow (l b : ℝ) := 1000*b/l
def offset (w l : ℝ) (z : ℂ) := radius z-center w l
def cut (w l b : ℝ) (z : ℂ) :=
  min (max (offset w l z) (slow l b*offset w l z-60*b)) (slow l b*offset w l z+60*b)

variable {w l b s : ℝ} {z : ℂ}

namespace Room

variable (h : Room w l b)
include h

theorem thin : 10^20*b ≤ l := by
  have hh : l ≤ 1 := by linarith only [h.length.2,h.scale.2]
  exact h.narrow.trans (by linarith only [mul_le_of_le_one_right h.length.1.le hh])

theorem scale_gap : 10^20*b ≤ w := h.thin.trans (by linarith only [h.length.2,h.scale.1])

theorem shift_bound (hs : s ∈ Icc 0 b) : shift w s ∈ Icc (0:ℝ) 1 := by
  have hw := h.scale.1
  have hp := hs.1
  refine ⟨by unfold shift; positivity,?_⟩
  rw [shift,div_le_iff₀ (by positivity)]
  linarith only [pow_le_pow_left₀ h.length.1.le h.length.2 2,h.narrow,hs.2,h.pos]

theorem ratio : slow l b ∈ Ioc (0:ℝ) 1 := by
  unfold slow
  exact ⟨div_pos (mul_pos (by norm_num) h.pos) h.length.1,
    (div_le_iff₀ h.length.1).mpr (by linarith only [h.thin,h.pos])⟩

theorem scale_mul : slow l b*l = 1000*b := div_mul_cancel₀ _ h.length.1.ne'

theorem lip : LipschitzWith 1 (cut w l b) := by
  have hd : LipschitzWith 1 (offset w l) := lip_shift radius_lip _
  have hl : LipschitzWith 1 (fun z => slow l b*offset w l z) := by
    refine lipschitzWith_iff_dist_le_mul.mpr fun x y => le_trans ?_ (hd.dist_le_mul _ _)
    rw [Real.dist_eq,Real.dist_eq,← mul_sub,abs_mul,abs_of_pos h.ratio.1]
    exact mul_le_of_le_one_left (abs_nonneg _) h.ratio.2
  unfold cut
  simpa only [max_self,sub_neg_eq_add] using
    (hd.max (lip_shift hl (60*b))).min (lip_shift hl (-(60*b)))

theorem low (hz : offset w l z ≤ -(l/10)) : cut w l b z < -(120*b) := by
  unfold cut
  refine min_lt_of_left_lt (max_lt ?_ ?_)
  · linarith only [hz,h.thin,h.pos]
  linarith only [mul_le_mul_of_nonneg_left hz h.ratio.1.le,h.scale_mul,h.pos]

theorem high (hz : l/10 ≤ offset w l z) : 120*b < cut w l b z := by
  unfold cut
  refine lt_min (lt_max_of_lt_left ?_) ?_
  · linarith only [hz,h.thin,h.pos]
  linarith only [mul_le_mul_of_nonneg_left hz h.ratio.1.le,h.scale_mul,h.pos]

theorem middle (hz : |cut w l b z| ≤ 120*b) : |offset w l z| < l/10 :=
  abs_lt.mpr ⟨lt_of_not_ge fun he => (h.low he).not_ge (abs_le.mp hz).1,
    lt_of_not_ge fun he => (h.high he).not_ge (abs_le.mp hz).2⟩

theorem short (hz : |cut w l b z| ≤ 51*b) : |offset w l z| ≤ 51*b := by
  obtain ⟨hl,hu⟩ := abs_le.mp hz
  rw [cut,le_min_iff] at hl
  rw [cut,min_le_iff] at hu
  rw [abs_le]
  constructor
  · by_contra! hh
    rcases le_max_iff.mp hl.1 with hg|hg
    · exact hh.not_ge hg
    linarith only [hg,mul_nonpos_of_nonneg_of_nonpos h.ratio.1.le
      (show offset w l z ≤ 0 by linarith only [hh,h.pos]),h.pos]
  by_contra! hh
  rcases hu with hg|hg
  · exact hh.not_ge ((le_max_left _ _).trans hg)
  linarith only [hg,mul_nonneg h.ratio.1.le
    (show 0 ≤ offset w l z by linarith only [hh,h.pos]),h.pos]

theorem room (hz : |offset w l z| ≤ l/1000) : |cut w l b z| < 110*b := by
  have hh := mul_le_mul_of_nonneg_left (abs_le.mp hz).1 h.ratio.1.le
  have hi := mul_le_mul_of_nonneg_left (abs_le.mp hz).2 h.ratio.1.le
  exact abs_lt.mpr ⟨lt_min (lt_max_of_lt_right (by linarith only [hh,h.scale_mul,h.pos]))
      (by linarith only [hh,h.scale_mul,h.pos]),
    min_lt_of_right_lt (by linarith only [hi,h.scale_mul,h.pos])⟩

end Room

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H}

local notation "𝓜" => planeNet G.net

theorem radius_rim (m : Seamless 𝓜) (hr : Corner.Rotations G ξ) (s : ℝ) :
    Seam 𝓜 {z | radius z = s} := (Pivot.axis 0).chord_seam m hr s

theorem linear_rim (m : Seamless 𝓜) (hr : Corner.Rotations G ξ) (a s : ℝ)
    (hk : 0 < b) (w l : ℝ) :
    Seam 𝓜 {z | b*offset w l z+a = s} := by
  refine (radius_rim m hr (center w l+(s-a)/b)).mono m ?_
    (isClosed_eq (continuous_const.mul ((lip_shift radius_lip _).continuous) |>.add continuous_const)
      continuous_const)
  intro z hz
  change radius z = center w l+(s-a)/b
  change b*(radius z-center w l)+a = s at hz
  rw [← sub_eq_iff_eq_add',eq_div_iff hk.ne']
  linarith only [hz]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Wing.Collar
end
