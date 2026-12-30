module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Latitude.Expansion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The cosine error is quadratic in the length of the arc. A radial
margin εh absorbs it uniformly on the patch. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Latitude

open Filter Metric Real Set
open Loop (patch)
open UniqueCFT.Entropy.Sweep (magnify)
open UniqueCFT.Entropy.Sweep.ArcLoop (orbit_re orbit_im orbit_norm)
open scoped Topology ComplexConjugate

variable {θ r s t h ε : ℝ} {z w : ℂ}

open Corner.Shape (angle radius)
open UniqueCFT.Entropy.Sweep (direction norm_mul_direction)

variable {q : ℝ}

structure Short (ε h : ℝ) : Prop where
  pos : 0 < ε
  unit : ε ≤ 1
  length : 0 < h
  small : h < ε/100

variable {u c : ℝ}

theorem Short.bound (l : Short ε h) : h ≤ 1/10 := by linarith only [l.unit,l.small]

theorem Short.one (l : Short ε h) : h ≤ 1 := by linarith only [l.bound]

private theorem Short.margin (l : Short ε h) (hr : r ∈ widths) :
    cos r + 4*h^2 < cos (r-ε*h) ∧ cos (r+ε*h) + 4*h^2 < cos r := by
  have hs : 1/3 < sin r := by
    have hu := pow_le_pow_left₀ (widths_pos hr).le hr.2.le 3
    linarith only [hr.1,hu,sin_ge_sub_cube (widths_pos hr).le]
  have he : |ε*h| ≤ h := by
    rw [abs_of_pos (mul_pos l.pos l.length)]
    exact mul_le_of_le_one_left l.length.le l.unit
  have hi := (abs_le.mp (cosine_shift r he l.one)).1
  have hj := (abs_le.mp (cosine_shift r (show |-(ε*h)| ≤ h by rw [abs_neg]; exact he) l.one)).2
  rw [sub_neg_eq_add] at hj
  have h₁ := mul_lt_mul_of_pos_right hs (mul_pos l.pos l.length)
  have h₂ := mul_lt_mul_of_pos_right l.small l.length
  constructor <;> linarith only [hi,hj,h₁,h₂,sq_nonneg h]

private theorem Short.cosine (l : Short ε h) (hr : r ∈ widths) (hu : u ≤ π+h)
    (hl : cos r < cos u + 4*h^2) : u < r+ε*h := by
  have hm := (l.margin hr).2
  have hp := add_pos (widths_pos hr) (mul_pos l.pos l.length)
  have he : ε*h ≤ h := mul_le_of_le_one_left l.length.le l.unit
  have ht : r + ε*h ≤ π - h := by linarith only [hr.2,l.bound,he,pi_gt_three]
  by_contra! hn
  rcases le_total u π with hh|hh
  · linarith only [hm,hl,cos_le_cos_of_nonneg_of_le_pi hp.le hh hn]
  have hx : r+ε*h ≤ 2*π - u := by linarith only [ht,hu]
  have hy := cos_le_cos_of_nonneg_of_le_pi hp.le (by linarith only [hh] : 2*π-u ≤ π) hx
  rw [cos_two_pi_sub] at hy
  linarith only [hm,hl,hy]

theorem Short.inside (l : Short ε h) (hr : r ∈ widths) (hu : u ∈ Ico 0 π)
    (hc : |c| ≤ 1) (hz : u < r+h*(max c 0-ε)) :
    ∃ s ∈ Icc 0 h, cos r + 4*h^2 < cos (u-c*s) := by
  let s := if 0 ≤ c then h else 0
  have hs : s ∈ Icc 0 h := by
    unfold s
    split
    · exact ⟨l.length.le,le_rfl⟩
    · exact ⟨le_rfl,l.length.le⟩
  have he : c*s = h*max c 0 := by
    unfold s
    split
    next h => rw [max_eq_left h,mul_comm]
    next h => rw [max_eq_right (not_le.mp h).le,mul_zero,mul_zero]
  have hv := mul_le_of_le_one_right l.length.le (max_le (abs_le.mp hc).2 zero_le_one)
  have hd := mul_le_of_le_one_left l.length.le l.unit
  have ha : |u-c*s| ≤ r-ε*h := by
    rw [he,abs_le]
    constructor <;> linarith only [hu.1,hz,hv,hd,l.bound,hr.1]
  have hb : r-ε*h ≤ π := by linarith only [hr.2,mul_pos l.pos l.length,pi_gt_three]
  have ht := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hb ha
  rw [cos_abs] at ht
  exact ⟨s,hs,(l.margin hr).1.trans_le ht⟩

theorem Short.outside (l : Short ε h) (hr : r ∈ widths) (hu : u ∈ Ico 0 π)
    (hc : |c| ≤ 1) (hs : s ∈ Icc 0 h) (hz : cos r < cos (u-c*s) + 4*h^2) :
    u < r+h*(max c 0+ε) := by
  have he := product_bound hc (show |s| ≤ h by rw [abs_of_nonneg hs.1]; exact hs.2)
  have hi : u-c*s ≤ π+h := by linarith only [hu.2,(abs_le.mp he).1]
  have hj := mul_le_mul (le_max_left c 0) hs.2 hs.1 (le_max_right _ _)
  linarith only [l.cosine hr hi hz,hj]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Latitude
