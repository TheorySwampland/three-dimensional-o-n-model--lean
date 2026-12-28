module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

/-! A rounded positive part. Its derivative is one outside the
transition interval, so an affine continuation agrees exactly with
the original height on the outer side of a face. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Surface

open Set MeasureTheory intervalIntegral

def clipped (a x : ℝ) := max (min (x/a) 1) 0

def ramp (a x : ℝ) := ∫ t in (0:ℝ)..x, clipped a t

variable {a x y s : ℝ}

theorem clipped_continuous (a : ℝ) : Continuous (clipped a) :=
  ((continuous_id.div_const a).min continuous_const).max continuous_const

theorem clipped_mem (a x : ℝ) : clipped a x ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_right _ _,max_le (min_le_right _ _) zero_le_one⟩

theorem clipped_lip (ha : 0 < a) (x y : ℝ) :
    |clipped a x - clipped a y| ≤ |x-y| / a := by
  unfold clipped
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  have h := abs_min_sub_min_le_max (x/a) 1 (y/a) 1
  rwa [sub_self,abs_zero,max_eq_left (abs_nonneg _),← sub_div,abs_div,abs_of_pos ha] at h

theorem ramp_derivative (a x : ℝ) : HasDerivAt (ramp a) (clipped a x) x :=
  integral_hasDerivAt_right ((clipped_continuous a).intervalIntegrable 0 x)
    (clipped_continuous a).stronglyMeasurable.stronglyMeasurableAtFilter
    (clipped_continuous a).continuousAt

theorem ramp_lip (a x y : ℝ) : |ramp a x - ramp a y| ≤ |x-y| := by
  have h := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := ramp a) (f' := clipped a) (C := 1)
    (fun t _ => (ramp_derivative a t).hasDerivWithinAt)
    (fun t _ => by rw [Real.norm_eq_abs,abs_of_nonneg (clipped_mem a t).1]; exact (clipped_mem a t).2)
    (mem_univ y) (mem_univ x)
  simpa only [one_mul,Real.norm_eq_abs] using h

theorem ramp_zero (ha : 0 < a) (hx : x ≤ 0) : ramp a x = 0 := by
  have eq : EqOn (clipped a) (fun _ => 0) (uIcc 0 x) := by
    rw [uIcc_of_ge hx]
    intro t ht
    exact max_eq_right ((min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg ht.2 ha.le))
  rw [ramp,integral_congr eq]
  simp

theorem ramp_nonneg (ha : 0 < a) (x : ℝ) : 0 ≤ ramp a x := by
  rcases le_total x 0 with hx|hx
  · exact (ramp_zero ha hx).ge
  exact integral_nonneg_of_forall hx fun t => (clipped_mem a t).1

theorem ramp_upper (ha : 0 < a) (x : ℝ) : ramp a x ≤ max x 0 := by
  rcases le_total x 0 with hx|hx
  · rw [ramp_zero ha hx]
    exact le_max_right _ _
  have h := ramp_lip a x 0
  rw [ramp_zero ha le_rfl,sub_zero,sub_zero,abs_of_nonneg hx] at h
  exact ((le_abs_self _).trans h).trans (le_max_left _ _)

theorem ramp_affine (ha : 0 < a) (hx : a ≤ x) :
    ramp a x = ramp a a + (x-a) := by
  have eq : EqOn (clipped a) (fun _ => 1) (uIcc a x) := by
    rw [uIcc_of_le hx]
    intro t ht
    rw [clipped,min_eq_right ((one_le_div ha).mpr ht.1),max_eq_left zero_le_one]
  rw [ramp,ramp,← integral_add_adjacent_intervals
    ((clipped_continuous a).intervalIntegrable 0 a)
    ((clipped_continuous a).intervalIntegrable a x),integral_congr eq,intervalIntegral.integral_const,
    smul_eq_mul,mul_one]

def ridge (s x : ℝ) := ramp (s/20) (x-s) + ramp (s/20) (-x-s)
def tilt (s x : ℝ) := clipped (s/20) (x-s) - clipped (s/20) (-x-s)

theorem ridge_derivative (s x : ℝ) : HasDerivAt (ridge s) (tilt s x) x := by
  have h := ((ramp_derivative (s/20) (x-s)).comp x ((hasDerivAt_id' x).sub_const s)).add
    ((ramp_derivative (s/20) (-x-s)).comp x ((hasDerivAt_id' x).neg.sub_const s))
  simpa only [Function.comp_def,mul_one,mul_neg,sub_eq_add_neg,tilt] using! h

theorem tilt_lip (hs : 0 < s) (x y : ℝ) :
    |tilt s x - tilt s y| ≤ 40 * |x-y| / s := by
  have ha : 0 < s/20 := by positivity
  rw [tilt,tilt,sub_sub_sub_comm]
  refine (abs_sub _ _).trans ((add_le_add
    (clipped_lip ha (x-s) (y-s)) (clipped_lip ha (-x-s) (-y-s))).trans_eq ?_)
  rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right,neg_sub_neg,abs_sub_comm y x]
  ring

theorem ridge_nonneg (hs : 0 < s) (x : ℝ) : 0 ≤ ridge s x :=
  add_nonneg (ramp_nonneg (by positivity) _) (ramp_nonneg (by positivity) _)

theorem ridge_zero (hs : 0 < s) (hx : |x| ≤ s) : ridge s x = 0 := by
  rw [ridge,ramp_zero (by positivity) (sub_nonpos.mpr (abs_le.mp hx).2),
    ramp_zero (by positivity) (by linarith only [(abs_le.mp hx).1]),add_zero]

theorem ridge_lip (s x y : ℝ) : |ridge s x - ridge s y| ≤ 2 * |x-y| := by
  rw [ridge,ridge,add_sub_add_comm,two_mul]
  refine (abs_add_le _ _).trans (add_le_add ((ramp_lip _ _ _).trans_eq ?_)
    ((ramp_lip _ _ _).trans_eq ?_))
  · rw [sub_sub_sub_cancel_right]
  · rw [sub_sub_sub_cancel_right,neg_sub_neg,abs_sub_comm]

theorem ridge_even (s x : ℝ) : ridge s (-x) = ridge s x := by
  rw [ridge,ridge,neg_neg,add_comm]

theorem ridge_upper (hs : 0 < s) (x : ℝ) : ridge s x ≤ max (|x|-s) 0 := by
  have h (y : ℝ) (hy : 0 ≤ y) : ridge s y ≤ max (y-s) 0 := by
    rw [ridge,ramp_zero (by positivity) (show -y-s ≤ 0 by linarith),add_zero]
    exact ramp_upper (by positivity) _
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx]
    exact h x hx
  rw [abs_of_nonpos hx,← ridge_even s x]
  exact h _ (neg_nonneg.mpr hx)

theorem ridge_affine (hs : 0 < s) (hx : s + s/20 ≤ x) :
    ridge s x = ramp (s/20) (s/20) + ((x-s)-s/20) := by
  rw [ridge,ramp_zero (by positivity) (show -x-s ≤ 0 by linarith),add_zero,
    ramp_affine (by positivity) (by linarith : s/20 ≤ x-s)]

theorem ridge_lower (hs : 0 < s) (x : ℝ) : |x|-s-s/20 ≤ ridge s x := by
  have h (y : ℝ) : y-s-s/20 ≤ ridge s y := by
    rcases le_total (s+s/20) y with hy|hy
    · rw [ridge_affine hs hy]
      exact le_add_of_nonneg_left (ramp_nonneg (by positivity) _)
    exact le_trans (by linarith : y-s-s/20 ≤ 0) (ridge_nonneg hs y)
  rw [sub_le_iff_le_add,sub_le_iff_le_add,abs_le]
  constructor
  · linarith only [h (-x),ridge_even s x]
  · linarith only [h x]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Surface
