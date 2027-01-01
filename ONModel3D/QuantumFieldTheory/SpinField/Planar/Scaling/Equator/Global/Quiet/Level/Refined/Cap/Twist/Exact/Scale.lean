module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Fan.Radius
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use one auxiliary aperture parameter for the entire finite tree.
After a common small contraction every window is strictly nested,
while the surrounding chart expands and remains inside the disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Exact

open Set Metric Real
open scoped Pointwise

variable {u w p q a b r t s : ℝ} {n j k N : ℕ} {e z : ℂ} {E F : Set ℂ}

def scale (u t : ℝ) := 1-u*t/64

def multiplier (t : ℝ) := 130-t

def reach (q u t : ℝ) := q + u*t/64

def chart (q u t : ℝ) := reach q u t / scale u t

theorem multiplier_range (ht : t ∈ Ioo (1:ℝ) 2) : multiplier t ∈ Icc (128:ℝ) 129 := by
  unfold multiplier
  constructor <;> linarith only [ht.1,ht.2]

theorem scale_range (hu : u ∈ Ioc (0:ℝ) (1/8)) (ht : t ∈ Ioo (1:ℝ) 2) :
    scale u t ∈ Icc (1/2:ℝ) 1 := by
  unfold scale
  constructor <;> linarith only [mul_le_mul_of_nonneg_left ht.1.le hu.1.le,
    mul_le_mul_of_nonneg_left ht.2.le hu.1.le,hu.1,hu.2]

theorem positive (hu : u ∈ Ioc (0:ℝ) (1/8)) (ht : t ∈ Ioo (1:ℝ) 2) :
    0 < scale u t := one_half_pos.trans_le (scale_range hu ht).1

theorem decreasing (hu : 0 < u) (hst : s < t) : scale u t < scale u s := by
  unfold scale
  linarith only [mul_lt_mul_of_pos_left hst hu]

theorem increasing (hu : 0 < u) (hst : s < t) (q : ℝ) : reach q u s < reach q u t := by
  unfold reach
  linarith only [mul_lt_mul_of_pos_left hst hu]

theorem room (hu : u ∈ Ioc (0:ℝ) (1/8)) (ht : t ∈ Ioo (1:ℝ) 2)
    (hq : 0 < q) (hl : q ≤ 1-u/4) :
    q + u/64 < chart q u t ∧ chart q u t ≤ 1-u/8 := by
  have hs := scale_range hu ht
  have ha := positive hu ht
  rw [chart,lt_div_iff₀ ha,div_le_iff₀ ha]
  have hp := hu.1
  have hb : q + u/64 < reach q u t := by
    unfold reach
    linarith only [mul_lt_mul_of_pos_left ht.1 hp]
  refine ⟨(mul_le_of_le_one_right (by positivity) hs.2).trans_lt hb,?_⟩
  have hi : 1-u/32 ≤ scale u t := by
    unfold scale
    linarith only [mul_le_mul_of_nonneg_left ht.2.le hp.le]
  unfold reach
  linarith only [hl,hp,mul_le_mul_of_nonneg_left ht.2.le hp.le,hi,
    mul_le_mul_of_nonneg_left hs.2 hp.le]

theorem separation (hst : s < t) (hw : u ≤ w) :
    scale u s - scale u t ≤ (t-s)*w/64 := by
  unfold scale
  linarith only [mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr hst.le)]

theorem enlargement (hu : u ∈ Ioc (0:ℝ) (1/8)) (hs : s ∈ Ioo (1:ℝ) 2)
    (ht : t ∈ Ioo (1:ℝ) 2) (hst : s < t) (hw : u ≤ w) :
    scale u t * (multiplier t*w) + (scale u s - scale u t) < scale u s * (multiplier s*w) := by
  have hp := hu.1.trans_le hw
  have h₁ := separation hst hw
  have h₂ := mul_le_mul_of_nonneg_right (decreasing hu.1 hst).le
    (mul_nonneg (show 0 ≤ multiplier t by linarith only [(multiplier_range ht).1]) hp.le)
  have h₃ := mul_le_mul_of_nonneg_right (scale_range hu hs).1 (mul_pos (sub_pos.mpr hst) hp).le
  unfold multiplier at h₂ ⊢
  linarith only [h₁,h₂,h₃,mul_pos (sub_pos.mpr hst) hp]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Exact
end
