module

public import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Vertical growth via Phragmén–Lindelöf in the upper quadrants,
ising-ii/prism/sampling.md, lines 66–70 and 89–93, and layer.md, lines 101–107. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism.Sampling

open Complex Filter Asymptotics

private theorem upper_bound {f : ℂ → ℂ} (hf : Differentiable ℂ f) {C R : ℝ}
    (hc : 0 ≤ C) (hr : 0 ≤ R) (hg : ∀ z, ‖f z‖ ≤ C * Real.exp (R * ‖z‖))
    (hb : ∀ x : ℝ, ‖f x‖ ≤ C) {z : ℂ} (hz : 0 ≤ z.im) :
    ‖f z‖ ≤ C * Real.exp (R * z.im) := by
  let g (w : ℂ) := f w * Complex.exp ((R : ℂ) * w * I)
  have hd : Differentiable ℂ g :=
    hf.mul ((differentiable_id.const_mul (R : ℂ)).mul_const I).cexp
  have hn (w : ℂ) : ‖g w‖ = ‖f w‖ * Real.exp (-(R * w.im)) := by
    simp only [g, norm_mul, Complex.norm_exp, mul_I_re, mul_im, ofReal_re, ofReal_im,
      zero_mul, add_zero]
  have hO (l : Filter ℂ) : g =O[l] fun w => Real.exp ((R + R) * ‖w‖ ^ (1 : ℝ)) := by
    refine isBigO_iff.mpr ⟨C, Eventually.of_forall fun w => ?_⟩
    rw [hn, Real.rpow_one, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine (mul_le_mul_of_nonneg_right (hg w) (Real.exp_pos _).le).trans ?_
    rw [mul_assoc, ← Real.exp_add, add_mul, ← mul_neg]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left ((neg_le_abs _).trans (abs_im_le_norm w)) hr))) hc
  have hre (x : ℝ) : ‖g x‖ ≤ C := by
    simpa only [hn, ofReal_im, mul_zero, neg_zero, Real.exp_zero, mul_one] using hb x
  have him (x : ℝ) (hx : 0 ≤ x) : ‖g (x * I)‖ ≤ C := by
    rw [hn, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), mul_I_im, ofReal_re]
    simpa only [norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_of_nonneg hx] using
      hg (x * I)
  rw [← div_le_iff₀ (Real.exp_pos _), div_eq_mul_inv, ← Real.exp_neg, ← hn]
  rcases le_total 0 z.re with he | he
  · exact PhragmenLindelof.quadrant_I hd.diffContOnCl
      ⟨1, one_lt_two, R + R, hO _⟩ (fun x _ => hre x) him he hz
  · exact PhragmenLindelof.quadrant_II hd.diffContOnCl
      ⟨1, one_lt_two, R + R, hO _⟩ (fun x _ => hre x) him he hz

theorem vertical_bound {f : ℂ → ℂ} (hf : Differentiable ℂ f) {C R : ℝ}
    (hc : 0 ≤ C) (hr : 0 ≤ R) (hg : ∀ z, ‖f z‖ ≤ C * Real.exp (R * ‖z‖))
    (hb : ∀ x : ℝ, ‖f x‖ ≤ C) (z : ℂ) :
    ‖f z‖ ≤ C * Real.exp (R * |z.im|) := by
  rcases le_total 0 z.im with hz | hz
  · rw [abs_of_nonneg hz]
    exact upper_bound hf hc hr hg hb hz
  · have h := upper_bound (hf.comp differentiable_neg) hc hr
      (fun w => by simpa only [Function.comp_apply, norm_neg] using hg (-w))
      (fun x => by simpa only [Function.comp_apply, ofReal_neg] using hb (-x))
      (z := -z) (by simpa only [neg_im, neg_nonneg] using hz)
    simpa only [Function.comp_apply, neg_neg, neg_im, abs_of_nonpos hz] using h

end QFTModel.ONModel3D.StatisticalMechanics.Prism.Sampling
end
