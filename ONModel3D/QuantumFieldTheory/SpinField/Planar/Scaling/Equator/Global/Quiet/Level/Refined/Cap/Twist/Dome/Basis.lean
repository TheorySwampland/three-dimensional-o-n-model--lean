module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Dome.Chord
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Exact.Choice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Sheet.Frame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A fixed radius ratio suffices for every terminal disk,
uniformly in the auxiliary aperture parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Dome

open Set Metric Real
open scoped Pointwise ComplexConjugate
open Exact (scale multiplier reach chart outer)

variable {p q u r w c R a b s t l : ℝ} {e z : ℂ} {k n N j : ℕ}
    {E F : Set ℂ}

structure Basis (p q u w c l : ℝ) : Prop extends Fan.Strip p q u where
  margin : q ≤ 1-u/4
  narrowest : u ≤ w
  minimum : c*w/2 < u
  lower : 0 < c
  length : 0 < l
  radius : l*w ≤ 1/8
  height : 10000000 ≤ l*c

def center (q l w : ℝ) (e : ℂ) := (q-l*w) • e

def depth (l w u t : ℝ) := l*w + u*t/128

def ratio (l c : ℝ) := (l+c/512)/(l+c/256)

theorem ratio_range (hl : 0 < l) (hc : 0 < c) : ratio l c ∈ Ioo (0:ℝ) 1 := by
  unfold ratio
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith only [hc])⟩

namespace Basis

variable (h : Basis p q u w c l)
include h

theorem width : 0 < w := h.positive.trans_le h.narrowest

theorem valid : u ∈ Ioc (0:ℝ) (1/8) := ⟨h.positive,h.narrow⟩

theorem factor : q-l*w ∈ Icc (0:ℝ) 1 := by
  constructor
  · linarith only [h.order,h.inside,h.narrow,h.radius]
  exact (sub_le_self _ (mul_pos h.length h.width).le).trans h.outside

theorem room (ht : t ∈ Ioo (1:ℝ) 2) : (l+c/256)*w < depth l w u t := by
  unfold depth
  linarith only [h.minimum,h.positive,mul_lt_mul_of_pos_left ht.1 h.positive]

theorem thick (ht : t ∈ Ioo (1:ℝ) 2) : 0 < depth l w u t := by
  have hp := h.length
  have hw := h.width
  have hc := h.lower
  exact lt_trans (by positivity) (h.room ht)

theorem small (ht : t ∈ Ioo (1:ℝ) 2) : depth l w u t ≤ (l+1)*w := by
  unfold depth
  linarith only [h.narrowest,h.positive,mul_lt_mul_of_pos_left ht.2 h.positive]

theorem scaled (ht : t ∈ Ioo (1:ℝ) 2) (he : ‖e‖ = 1)
    (hz : ‖z‖ ≤ q) (hd : dist z e ≤ 130*w) :
    z ∈ ball (center q l w e) (depth l w u t * ratio l c) := by
  have hp := h.length
  have hc := h.lower
  have hw := h.width
  have hb := contains he h.factor hp hw (half_pos (mul_pos hc hw)) h.height le_rfl hz hd
  refine ball_subset_ball ?_ hb
  have hi := mul_le_mul_of_nonneg_right (h.room ht).le (ratio_range hp hc).1.le
  refine le_trans ?_ hi
  unfold ratio
  rw [mul_right_comm, mul_div_cancel₀ _ (show l+c/256 ≠ 0 by positivity)]
  exact le_of_eq (by ring)

end Basis

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Dome
end
