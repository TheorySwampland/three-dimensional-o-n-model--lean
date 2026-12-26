module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Entire
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Gaussian.Line
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Tilt

/-! A positive first parameter detects a non-Gaussian real marginal.
The real and imaginary parts of a complex source are evaluations on
two real vector tests, and the exponential envelope controls their tilt. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit

open Critical NonGaussian MeasureTheory ProbabilityTheory

private theorem parts (A : Source) (t : ℂ) :
    ∃ x y : SpinTest 2, ∀ ω : Field 2, (ω x : ℂ) + Complex.I * ω y = t * amplitude A ω := by
  let u : SpinTest 2 := componentTest 0 (A 0) + componentTest 0 (A 1)
  let v : SpinTest 2 := componentTest 1 (A 0) - componentTest 1 (A 1)
  refine ⟨t.re • u - t.im • v, t.im • u + t.re • v, fun ω => ?_⟩
  apply Complex.ext <;> simp [u, v, amplitude, magnetic, Complex.mul_re, Complex.mul_im] <;> ring

private theorem parts_bound (x y : ℝ) :
    |x| + |y| ≤ 2 * ‖(x : ℂ) + Complex.I * y‖ := by
  let z := (x : ℂ) + Complex.I * y
  have hr : z.re = x := by simp [z]
  have hi : z.im = y := by simp [z]
  simpa only [hr, hi, two_mul] using
    add_le_add (Complex.abs_re_le_norm z) (Complex.abs_im_le_norm z)

theorem marginal_of_first {μ : FieldLaw 2} {A : Source} (hm : RegularLaw μ)
    (hn : IsNondegenerate μ) (ha : Valid A) (hp : 0 < first μ A) : HasNonGaussianMarginal μ := by
  unfold HasNonGaussianMarginal
  by_contra! hG
  obtain ⟨t, ht⟩ := (first_pos_iff hm ha).mp hp
  obtain ⟨x, y, he⟩ := parts A t
  have hi (r : ℝ) : Integrable
      (fun ω : Field 2 => Real.exp (r * (|ω x| + |ω y|))) μ.toMeasure := by
    refine (exp_integrable hm ha (|r| * (2 * ‖t‖))).mono'
      (Real.continuous_exp.comp (continuous_const.mul
        ((continuous_eval_const x).abs.add (continuous_eval_const y).abs))).aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp, mul_assoc, mul_assoc]
    refine mul_le_mul (le_abs_self _) ((parts_bound (ω x) (ω y)).trans ?_)
      (by positivity) (abs_nonneg _)
    rw [he, norm_mul]
    gcongr
    exact (norm_add_le _ _).trans_eq (by rw [Complex.norm_conj])
  have h := gaussian_line_ne hm hn hG x y
    (entire_tilt (continuous_eval_const x) (continuous_eval_const y) hi) Complex.I
  simp_rw [he] at h
  exact h ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit
