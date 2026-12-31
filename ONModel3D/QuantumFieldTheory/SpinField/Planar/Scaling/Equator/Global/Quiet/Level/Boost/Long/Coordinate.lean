module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Long.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Long.Frame
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The gnomonic coordinate along the equator is increasing.
The normal displacement contributes only a quadratic error to
that coordinate in the physical chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Long

open Set Real Biarc

variable {c a s w p m r t x y : ℝ} {z : ℂ}

def axisX (x : ℝ) := x/4-1/x
def along (z : ℂ) := axisX z.re + z.im^2/(4*z.re)

theorem gain (hx : 0 < x) (h : x ≤ y) :
    (y-x)/4 ≤ axisX y - axisX x := by
  unfold axisX
  linarith only [one_div_le_one_div_of_le hx h]

theorem travel (hx : 1 ≤ x) (h : x ≤ y) :
    axisX y - axisX x ≤ 2*(y-x) := by
  have hx' := zero_lt_one.trans_le hx
  have hy := hx'.trans_le h
  have hi : 1/x-1/y = (y-x)/(x*y) := by
    field_simp
  have hh := div_le_self (sub_nonneg.mpr h) (one_le_mul_of_one_le_of_one_le hx (hx.trans h))
  unfold axisX
  linarith only [hi,hh,h]

theorem axis_bound (hx : x ∈ Icc (7/5:ℝ) (13/5)) : |axisX x| ≤ 2/5 := by
  have hh := gain (by norm_num : (0:ℝ) < 7/5) hx.1
  have hj := gain (by linarith only [hx.1] : 0 < x) hx.2
  unfold axisX at *
  exact abs_le.mpr ⟨by linarith only [hh,hx.1],by linarith only [hj,hx.2]⟩

theorem along_bounds (hx : 1 ≤ z.re) (hy : |z.im| ≤ s) (hs : s ≤ 1) :
    axisX z.re ≤ along z ∧ along z ≤ axisX z.re + s := by
  have hp := zero_lt_one.trans_le hx
  refine ⟨le_add_of_nonneg_right (by positivity),add_le_add le_rfl ?_⟩
  refine (div_le_self (sq_nonneg _) (by linarith only [hx] : 1 ≤ 4*z.re)).trans ?_
  rw [← sq_abs]
  rw [sq]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hy.trans hs)).trans hy

theorem stereo_run (hx : 0 < z.re) (r : ℝ) :
    run r (stereo z) = (along z-r)*stereo z 1 := by
  rw [run,along,axisX,stereo_zero,stereo_one]
  have hd : 0 < 4+‖z‖^2 := by positivity
  field_simp
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  ring

theorem stereo_height (z : ℂ) (w : ℝ) : stereo z 2 < w*stereo z 1 ↔ z.im < w*z.re := by
  rw [stereo_two,stereo_one,← mul_div_assoc,div_lt_div_iff_of_pos_right (by positivity)]
  constructor <;> intro h <;> linarith only [h]

theorem stereo_sign (z : ℂ) : stereo z 2 < 0 ↔ z.im < 0 := by
  simpa only [zero_mul] using stereo_height z 0

theorem stereo_lower (hx : z.re ∈ Icc (1:ℝ) 3) (hy : |z.im| ≤ 1) : 1/4 < stereo z 1 := by
  rw [stereo_one,lt_div_iff₀ (by positivity)]
  have hh := pow_le_pow_left₀ (abs_nonneg _) hy 2
  rw [sq_abs] at hh
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  linarith only [hh,pow_le_pow_left₀ (zero_le_one.trans hx.1) hx.2 2,hx.1]

theorem stereo_large (hz : 1/4 < stereo z 1) : ‖z‖ ≤ 20 := by
  rw [stereo_one,lt_div_iff₀ (by positivity)] at hz
  by_contra! hn
  linarith only [hz,Complex.re_le_norm z,hn,sq_nonneg (‖z‖-20)]

theorem advance (hx : 0 < z.re) (hm : 0 < m) (hp : m*p = w)
    {l : ℝ} (hl : l+p ≤ along z) (hr : along z ≤ r-p) (hz : z.im < w*z.re) :
    z ∈ profile l r w m := by
  have hh : 0 < stereo z 1 := by rw [stereo_one]; positivity
  have hu := (stereo_height z w).mpr hz
  rw [profile,mem_preimage,mem_below,stereo_run hx,stereo_run hx]
  refine .inr ⟨hu,hu.trans_le ?_,hu.trans_le ?_⟩
  · rw [← hp,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith only [hl]) hh.le) hm.le
  rw [← hp]
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr hm.le) hh.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Long
end
