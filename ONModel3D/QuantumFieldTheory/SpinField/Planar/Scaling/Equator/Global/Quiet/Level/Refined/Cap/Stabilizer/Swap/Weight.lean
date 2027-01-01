module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Swap.Power
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform bounds on the reflected radii throughout the interval of levels used in the annulus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Swap

open Set Metric Filter
open Corner (circle)
open Cap.Window (ring)
open scoped Topology

variable {c z x y : ℂ} {b i o r s : ℝ} {A B : Set ℂ}

local notation "φ" => circle c b
local notation "T" => ring c i o

open Refined.Cell (envelope)
open Refined.Section (Axis axis_norm)
open Refined.Congruence (Pencil)

variable {d e : ℂ} {t a : ℝ} {σ : Bool}

theorem weight_size (hb : 0 < b) (hd : Axis d) (ht : t ∈ band b) :
    1/2 ≤ weight b d t ∧ weight b d t ≤ 8 := by
  have hn := strict hb hd ht
  have hu := ht.2
  have hl := ht.1
  unfold lower at hl
  unfold upper at hu
  unfold weight
  rw [le_div_iff₀ hn,div_le_iff₀ hn]
  have hh := pow_le_pow_left₀ (positive hb ht).le hu 2
  have hg := pow_le_pow_left₀ (show 0 ≤ 55/100*b from by positivity) hl.le 2
  have hk := pow_le_pow_left₀ (norm_nonneg _) (delta_bound hb hd) 2
  constructor <;> linarith only [hh,hg,hk,sq_nonneg b,sq_nonneg ‖delta b d‖]

theorem bound (hb : 0 < b) (hl : b < 2) (hc : ‖c‖ ≤ 2) (hd : Axis d)
    (ht : t ∈ band b) (σ : Bool) :
    ‖(frame c b σ d t).1‖ ≤ 24 ∧ (frame c b σ d t).2 ≤ 24 := by
  have hu := ht.2
  unfold upper at hu
  have he := delta_bound hb hd
  cases σ
  · change ‖c+delta b d‖ ≤ 24 ∧ t ≤ 24
    constructor <;> linarith only [norm_add_le c (delta b d),hc,he,hu,hl]
  change ‖c-weight b d t • delta b d‖ ≤ 24 ∧ weight b d t*t ≤ 24
  have hh := (weight_size hb hd ht).2
  constructor
  · refine (norm_sub_le ..).trans ?_
    rw [norm_smul,Real.norm_of_nonneg (weight_pos hb hd ht).le]
    linarith only [hc,he,hl,mul_le_mul_of_nonneg_right hh (norm_nonneg (delta b d))]
  linarith only [mul_le_mul_of_nonneg_right hh (positive hb ht).le,hu,hl]

theorem radius (hb : 0 < b) (hd : Axis d) (ht : t ∈ band b) (c : ℂ) (σ : Bool) :
    t ≤ 2*(frame c b σ d t).2 := by
  have hp := positive hb ht
  cases σ
  · change t ≤ 2*t
    linarith only [hp]
  change t ≤ 2*(weight b d t*t)
  linarith only [mul_le_mul_of_nonneg_right (weight_size hb hd ht).1 hp.le]

theorem reverse (hb : 0 < b) (hd : Axis d) (hr : r ∈ band b) (ht : t ∈ band b)
    (h : r ≤ t) : t-r ≤ 2*(weight b d r*r - weight b d t*t) := by
  have hh := mul_le_mul_of_nonneg_right (weight_size hb hd ht).1 (sub_nonneg.mpr h)
  have hp := positive hb hr
  have hl := strict hb hd hr
  have hu := strict hb hd ht
  have he : weight b d t*(t-r) ≤ weight b d r*r - weight b d t*t := by
    unfold weight
    rw [le_sub_iff_add_le,div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div,
      ← add_div,div_le_div_iff₀ hu hl]
    have hf := mul_nonneg (sq_nonneg b)
      (mul_nonneg (sub_nonneg.mpr h) (add_nonneg
        (mul_nonneg hp.le (sub_nonneg.mpr h)) (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num)
          (sq_nonneg ‖delta b d‖))))
    linarith only [hf]
  linarith only [hh,he]

theorem spread (hb : 0 < b) (hd : Axis d) (hr : r ∈ band b) (ht : t ∈ band b)
    (c : ℂ) (σ : Bool) : |r-t| ≤ 2*dist (frame c b σ d r) (frame c b σ d t) := by
  rw [Prod.dist_eq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right ..) (show (0:ℝ) ≤ 2 by norm_num))
  rw [Real.dist_eq]
  cases σ
  · change |r-t| ≤ 2*|r-t|
    linarith only [abs_nonneg (r-t)]
  change |r-t| ≤ 2*|weight b d r*r - weight b d t*t|
  rcases le_total r t with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [reverse hb hd hr ht h,le_abs_self (weight b d r*r - weight b d t*t)]
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  linarith only [reverse hb hd ht hr h,neg_le_abs (weight b d r*r - weight b d t*t)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Swap
end
