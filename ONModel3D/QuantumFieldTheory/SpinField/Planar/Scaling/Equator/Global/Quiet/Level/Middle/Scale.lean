module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Wing.Arm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Tip.Contact
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Choose a short arc increment between the quadratic error of
the frame and the width of its central disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Middle

open Set Real Biarc Tip Wing
open Refined.Latitude (belt widths sin_pos_belt)
open scoped RealInnerProductSpace
open scoped Classical

def stride (q w : ℝ) := q*w/10^5

structure Scale (q w : ℝ) : Prop where
  positive : 0 < q
  small : q ≤ 1/100
  wide : 0 < w
  narrow : 10^12*w ≤ q

variable {q w d L : ℝ}

namespace Scale

variable (a : Scale q w)
include a

theorem tiny : w ≤ 1/10^12 := by linarith only [a.small,a.narrow]

theorem inc : 0 < stride q w := by
  unfold stride
  have := a.positive
  have := a.wide
  positivity

theorem short : stride q w ≤ w/10^5 := by
  unfold stride
  linarith only [mul_le_mul_of_nonneg_right a.small a.wide.le,a.wide]

theorem room : 10^6*w^2 ≤ stride q w := by
  unfold stride
  linarith only [mul_le_mul_of_nonneg_right a.narrow a.wide.le,sq_nonneg w]

theorem inside : 10^4*stride q w ≤ q^2 := by
  unfold stride
  linarith only [mul_le_mul_of_nonneg_left a.narrow a.positive.le,sq_nonneg q]

theorem next : Scale q (stride q w/100) :=
  ⟨a.positive,a.small,div_pos a.inc (by norm_num),by linarith only [a.narrow,a.short,a.wide]⟩

end Scale

structure Step (q w L d : ℝ) : Prop extends Scale q w where
  time : 0 < d
  slow : 10^8*d ≤ w^2
  offset : 10^6 ≤ L*(stride q w)^2

namespace Step

variable (a : Step q w L d)
include a

theorem slow_width : 10^8*d ≤ w :=
  a.slow.trans (by linarith only [mul_le_mul_of_nonneg_left a.tiny a.wide.le,a.wide])

theorem slow_stride : 10^8*d ≤ stride q w := by
  linarith only [a.room,a.slow,a.time]

theorem short_time : d ≤ 1/10^8 := by
  linarith only [a.slow_width,a.tiny]

theorem slower : 10^8*d ≤ q^2 := by
  linarith only [a.slow_stride,a.inside,a.time]

theorem slope : 0 < L :=
  pos_of_mul_pos_left (lt_of_lt_of_le (by norm_num) a.offset) (sq_nonneg _)

theorem reserve : 10^6*d ≤ (L*d)*(stride q w)^2 := by
  linarith only [mul_le_mul_of_nonneg_right a.offset a.time.le]

theorem width : 1000*d ≤ Frame.width w (L*d) := by
  have hw : stride q w ≤ w := by linarith only [a.short,a.wide]
  have hl := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a.inc.le hw 2)
    (mul_pos a.slope a.time).le
  unfold Frame.width
  linarith only [hl,a.reserve,a.time]

end Step

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Middle
end
