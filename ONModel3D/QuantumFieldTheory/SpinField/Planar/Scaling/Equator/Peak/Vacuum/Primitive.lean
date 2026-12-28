module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Curvature.Finite
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Primitive of the radial vacuum integral on the three-sphere.
The upper endpoint is regular after combining the logarithm with its
quadratic zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Vacuum

open Filter Real Set MeasureTheory
open scoped Topology

def kernel (x : ℝ) : ℝ := (cos x ^ 2 * log (cos x ^ 2)) / sin x ^ 4

def primitive (x : ℝ) : ℝ :=
  (-(cos x / sin x) ^ 3 * log (cos x ^ 2) + 2 * (cos x / sin x + x)) / 3

variable {x : ℝ}

theorem sine_pos (hx : x ∈ Ioc 0 (π / 2)) : 0 < sin x :=
  sin_pos_of_pos_of_lt_pi hx.1 (hx.2.trans_lt (half_lt_self pi_pos))

theorem cosine_pos (hx : x ∈ Ioo 0 (π / 2)) : 0 < cos x :=
  cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr pi_div_two_pos).trans hx.1, hx.2⟩

private theorem cot_deriv (hs : 0 < sin x) :
    HasDerivAt (fun y => cos y / sin y) (-1 / sin x ^ 2) x := by
  convert! (hasDerivAt_cos x).div (hasDerivAt_sin x) hs.ne' using 1
  congr 1
  linarith only [sin_sq_add_cos_sq x]

private theorem log_deriv (hc : 0 < cos x) :
    HasDerivAt (fun y => log (cos y ^ 2)) (-(2 * sin x) / cos x) x := by
  convert! ((hasDerivAt_cos x).pow 2).log (pow_ne_zero 2 hc.ne') using 1
  norm_num
  field_simp

theorem derivative (hx : x ∈ Ioo 0 (π / 2)) : HasDerivAt primitive (kernel x) x := by
  have hs := sine_pos (Ioo_subset_Ioc_self hx)
  have hc := cosine_pos hx
  have ht := cot_deriv hs
  have hl := log_deriv hc
  have hd := ((((ht.pow 3).neg.mul hl).add
    ((ht.add (hasDerivAt_id' x)).const_mul 2)).div_const 3)
  convert! hd using 1
  unfold kernel
  norm_num
  field_simp
  linear_combination -(sin x ^ 2) * (sin_sq_add_cos_sq x)

private theorem primitive_continuous (hx : x ∈ Ioc 0 (π / 2)) : ContinuousAt primitive x := by
  have hs := (sine_pos hx).ne'
  have hm : Continuous (fun y : ℝ => cos y ^ 2 * log (cos y ^ 2)) :=
    continuous_mul_log.comp (continuous_cos.pow 2)
  have he : primitive = fun y => (-(cos y * (cos y ^ 2 * log (cos y ^ 2))) / sin y ^ 3 +
      2 * (cos y / sin y + y)) / 3 := by
    funext y
    rw [primitive, div_pow]
    ring
  rw [he]
  exact (((continuous_cos.mul hm).neg.continuousAt.div
    (continuous_sin.pow 3).continuousAt (pow_ne_zero _ hs)).add
      (continuousAt_const.mul ((continuous_cos.continuousAt.div
        continuous_sin.continuousAt hs).add continuousAt_id))).div_const _

/-- Evaluation between a positive polar cutoff and the antipode. -/
theorem integral (hx : x ∈ Ioo 0 (π / 2)) :
    (∫ u in x..π / 2, kernel u) = π / 3 - primitive x := by
  have hsub : Icc x (π / 2) ⊆ Ioc 0 (π / 2) := fun _ hu => ⟨hx.1.trans_le hu.1, hu.2⟩
  have hc : ContinuousOn primitive (Icc x (π / 2)) :=
    fun _ hu => (primitive_continuous (hsub hu)).continuousWithinAt
  have hk : ContinuousOn kernel (Icc x (π / 2)) :=
    (continuous_mul_log.comp (continuous_cos.pow 2)).continuousOn.div
      (continuous_sin.pow 4).continuousOn (fun _ hu => pow_ne_zero _ (sine_pos (hsub hu)).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.2.le hc
    (fun _ hy => derivative ⟨hx.1.trans hy.1, hy.2⟩)
    (hk.intervalIntegrable_of_Icc hx.2.le)]
  simp only [primitive, cos_pi_div_two, sin_pi_div_two]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Vacuum
