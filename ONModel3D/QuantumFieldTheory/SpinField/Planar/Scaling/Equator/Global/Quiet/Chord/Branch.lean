module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Chord.MotionMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! A signed disk cut is precisely the lower side of its circular
graph in the entire contact window. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Chord

open Set Real
open Loop.Probe.Tip.Chart

variable {p N t : ℝ} {j : End} {z c : ℂ}

private theorem side {s u x y : ℝ}
    (hp : Small p) (hN : 0 < N) (hs : 1/5 ≤ |s|)
    (hu : 1/2 ≤ cos u) (hy : |y| ≤ 2*p)
    (hz : z ∈ Strip.window (span p N)) (hx : |x+s*sin u| ≤ |s|/128)
    (hC : motion p N t c = axis N s)
    (h₁ : z.re - c.re = N*(x+s*sin u)) (h₂ : c.im = N*(y-s*cos u)) :
    piece (N*s) (motion p N t z) ↔ z.im < N*(pin s u x+y) := by
  have hn : s ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by norm_num) hs)
  have hbound : |z.im/N| < 16*p := by
    rw [abs_div,abs_of_pos hN,div_lt_iff₀ hN]
    have hh := hz.2
    unfold span at hh
    linarith only [hh]
  have hf : 0 < s*(z.im/N-y+s*cos u) := by
    rcases hn.lt_or_gt with h|h
    · rw [abs_of_neg h] at hs
      apply mul_pos_of_neg_of_neg h
      linarith only [hs,(abs_lt.mp hbound).2,(abs_le.mp hy).1,
        mul_le_mul_of_nonpos_left hu h.le,hp.bound]
    rw [abs_of_pos h] at hs
    apply mul_pos h
    linarith only [hs,(abs_lt.mp hbound).1,(abs_le.mp hy).2,
      mul_le_mul_of_nonneg_left hu h.le,hp.bound]
  have hg : 0 ≤ s*lift s (x+s*sin u) := by
    rw [lift,← mul_assoc,← sq]
    positivity
  let Y := z.im/N-y+s*cos u
  let H := lift s (x+s*sin u)
  have hm : 0 < N^3*(s*(Y+H)) := by
    rw [mul_add s]
    exact mul_pos (by positivity) (add_pos_of_pos_of_nonneg hf hg)
  have hEq : (N*s) * ((z.re-c.re)^2 + (z.im-c.im)^2 - (N*s)^2) =
      N^3*(s*(Y+H))*(Y-H) := by
    have h' : z.im-c.im = N*Y := by rw [h₂]; unfold Y; field_simp; ring
    have he : (x+s*sin u)^2 + H^2 = s^2 := lift_sq hn hx
    rw [h₁,h',mul_pow,mul_pow,mul_pow,← mul_add,← he]
    ring
  have hn' : N^3*(s*(Y+H))*(Y-H) < 0 ↔ Y-H < 0 := by
    conv_lhs => rhs; rw [← mul_zero (N^3*(s*(Y+H)))]
    exact mul_lt_mul_iff_right₀ hm
  rw [motion_piece hC,hEq,hn',sub_neg,pin,← div_lt_iff₀' hN]
  unfold Y H
  constructor <;> intro h <;> linarith only [h]

theorem first_branch (hp : Small p) (hb : p ≤ 1/100000) (hN : 0 < N)
    (ht : t ∈ range p j) (hz : z ∈ Strip.window (span p N)) :
    piece (N*t) (motion p N t z) ↔ z.im/N < front t (z.re/N) := by
  have hh : 1/5 ≤ |t| := (hp.radius ht).1.trans (le_abs_self _)
  have h := side hp hN hh (by norm_num : 1/2 ≤ cos 0) (y := 0)
    (by rw [abs_zero]; linarith only [hp.pos]) hz
    (front_valid hp hb ht (normalized hN (Ioo_subset_Icc_self hz.1)))
    (motion_axis p N t) (by simp [axis,mul_div_cancel₀ _ hN.ne']) (by simp [axis])
  simpa only [front,add_zero,div_lt_iff₀' hN] using h

theorem second_branch (hp : Small p) (hb : p ≤ 1/100000) (hN : 0 < N)
    (ht : t ∈ range p j) (hz : z ∈ Strip.window (span p N)) :
    piece (N*other p t) (motion p N t z) ↔ z.im/N < back p t (z.re/N) := by
  have hd : |-depth p| ≤ 2*p := by
    rw [abs_neg,depth,abs_of_nonneg (by positivity : 0 ≤ 101/50*p^2)]
    linarith only [mul_le_mul_of_nonneg_left hp.bound hp.pos.le,hp.pos]
  have hh : 1/5 ≤ |other p t| := le_trans (by norm_num) (other_size hp ht).1
  have h := side hp hN hh (tilt_min hp) hd hz
    (back_valid hp hb ht (normalized hN (Ioo_subset_Icc_self hz.1)))
    (motion_far hp ht N) (by dsimp [far]; field_simp; ring) rfl
  simpa only [back,← sub_eq_add_neg,div_lt_iff₀' hN] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Chord
