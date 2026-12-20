module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Absolute exponential moments in prism/sampling.md, lines 46–51 and
57–62. The two bounds on the density meet at |t| = B. In the middle
third of the strip both sides decay away from that cut at rate ≥ 1/3. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism.Sampling

open MeasureTheory Real

private theorem laplace_mass {a : ℝ} (ha : a < 0) :
    (∫ t : ℝ, exp (a * |t|)) = 2 * (-1 / a) := by
  rw [integral_comp_abs (f := fun t => exp (a * t)), integral_exp_mul_Ioi ha, mul_zero, exp_zero]

private theorem laplace_integrable {a : ℝ} (ha : a < 0) :
    Integrable (fun t : ℝ => exp (a * |t|)) := by
  apply Integrable.of_integral_ne_zero
  rw [laplace_mass ha]
  exact mul_ne_zero two_ne_zero (div_ne_zero (neg_ne_zero.mpr one_ne_zero) ha.ne)

variable {r B C : ℝ} {w : ℝ → ℂ}

theorem integrable_laplace (hm : Measurable w)
    (ht : ∀ t, ‖w t‖ ≤ C * (1+r)^2 * exp (r * (B - |t|))) {p : ℝ} (hp : |p| < r) :
    Integrable (fun t => exp (|p| * |t|) * ‖w t‖) := by
  have h := (laplace_integrable (sub_neg.mpr hp)).const_mul (C * (1+r)^2 * exp (r * B))
  have hm' : Continuous (fun t : ℝ => exp (|p| * |t|)) := by fun_prop
  refine h.mono' (hm'.measurable.mul hm.norm).aestronglyMeasurable ?_
  filter_upwards with t
  rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le (norm_nonneg _))]
  refine (mul_le_mul_of_nonneg_left (ht t) (exp_pos _).le).trans_eq ?_
  rw [mul_left_comm, mul_assoc (C * (1+r)^2), ← exp_add, ← exp_add]
  congr 2
  ring

private theorem laplace_cut (hr : 1 ≤ r) (hC : 0 ≤ C)
    (hw : ∀ t, ‖w t‖ ≤ C) (ht : ∀ t, ‖w t‖ ≤ C * (1+r)^2 * exp (r * (B - |t|)))
    {p : ℝ} (hp : r/3 ≤ p) (hq : p ≤ 2*r/3) (t : ℝ) :
    exp (p * |t|) * ‖w t‖ ≤ C * (1+r)^2 * exp (p*B) * exp ((-1/3) * abs (|t| - B)) := by
  have hC' : 0 ≤ C * (1+r)^2 := mul_nonneg hC (sq_nonneg _)
  rw [mul_assoc (C * (1+r)^2), ← exp_add]
  rcases le_total |t| B with h | h
  · have hu : ‖w t‖ ≤ C * (1+r)^2 :=
      (hw t).trans (le_mul_of_one_le_right hC (one_le_pow₀ (by linarith)))
    rw [abs_of_nonpos (sub_nonpos.mpr h), mul_comm]
    exact mul_le_mul hu (exp_le_exp.mpr (by
      linarith only [mul_nonneg (show 0 ≤ p-1/3 by linarith) (sub_nonneg.mpr h)]))
      (exp_pos _).le hC'
  · refine (mul_le_mul_of_nonneg_left (ht t) (exp_pos _).le).trans ?_
    rw [abs_of_nonneg (sub_nonneg.mpr h), mul_left_comm, ← exp_add]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hC'
    linarith only [mul_nonneg (show 0 ≤ r-p-1/3 by linarith) (sub_nonneg.mpr h)]

theorem laplace_bound (hr : 1 ≤ r) (_hB : 0 ≤ B) (hC : 0 ≤ C) (hm : Measurable w)
    (hw : ∀ t, ‖w t‖ ≤ C) (ht : ∀ t, ‖w t‖ ≤ C * (1+r)^2 * exp (r * (B - |t|)))
    (p : ℝ) (hp : r/3 ≤ p) (hq : p ≤ 2*r/3) :
    Integrable (fun t => exp (p * |t|) * ‖w t‖) ∧
      (∫ t, exp (p * |t|) * ‖w t‖) ≤ 12 * C * (1+r)^2 * exp (p*B) := by
  have hi := integrable_laplace hm ht (p := p) (abs_lt.mpr ⟨by linarith, by linarith⟩)
  rw [abs_of_nonneg (show 0 ≤ p by linarith)] at hi
  refine ⟨hi, ?_⟩
  let f : ℝ → ℝ := fun t => exp ((-1/3) * |t|)
  have hf : Integrable f := laplace_integrable (by norm_num)
  have he : (∫ t, f t) = 6 := by
    rw [show (∫ t, f t) = 2 * (-1 / (-1/3)) from laplace_mass (by norm_num)]
    norm_num
  let D := C * (1+r)^2 * exp (p*B)
  have hD : 0 ≤ D := mul_nonneg (mul_nonneg hC (sq_nonneg _)) (exp_pos _).le
  calc
    _ ≤ ∫ t, D * (f (t-B) + f (t+B)) := by
      refine integral_mono hi (((hf.comp_sub_right B).add (hf.comp_add_right B)).const_mul D) ?_
      intro t
      refine (laplace_cut hr hC hw ht hp hq t).trans (mul_le_mul_of_nonneg_left ?_ hD)
      rcases le_total 0 t with h | h
      · rw [abs_of_nonneg h]
        exact le_add_of_nonneg_right (exp_pos _).le
      · rw [abs_of_nonpos h, ← neg_add', abs_neg]
        exact le_add_of_nonneg_left (exp_pos _).le
    _ = _ := by
      rw [integral_const_mul, integral_add (hf.comp_sub_right B) (hf.comp_add_right B),
        integral_sub_right_eq_self f, integral_add_right_eq_self f, he]
      unfold D
      ring

end QFTModel.ONModel3D.StatisticalMechanics.Prism.Sampling
end
