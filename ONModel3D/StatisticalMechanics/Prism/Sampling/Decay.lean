module

public import ONModel3D.StatisticalMechanics.Prism.Sampling.Transform
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Vertical decay of compactly supported Laplace transforms by two
integrations by parts, ising-ii/prism/sampling.md, lines 39–51 and
89–93, and layer.md, lines 88–90 and 109. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism.Sampling

open MeasureTheory
open scoped ContDiff

variable {h : ℝ → ℂ}

theorem laplace_deriv (hc : ContDiff ℝ ∞ h) (hs : HasCompactSupport h) (z : ℂ) :
    laplace (deriv h) z = -z * laplace h z := by
  let f (t : ℝ) := Complex.exp (z * (t : ℂ))
  have hd (t : ℝ) : HasDerivAt f (z * f t) t := by
    simpa only [f, Complex.ofReal_one, mul_one, mul_comm z (Complex.exp _)] using
      ((hasDerivAt_id' t).ofReal_comp.const_mul z).cexp
  obtain ⟨hh, hh'⟩ := contDiff_infty_iff_deriv.mp hc
  have hi : Integrable (f * h) := integrable_laplace_compact hc.continuous hs z
  have hi' : Integrable (f * deriv h) := integrable_laplace_compact hh'.continuous hs.deriv z
  have hj : Integrable ((fun t => z * f t) * h) := by
    change Integrable (fun t => z * f t * h t)
    simp_rw [mul_assoc]
    exact hi.const_mul z
  have he := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := f) (v := h) (u' := fun t => z * f t) (v' := deriv h)
    (fun t _ => hd t) (fun t _ => (hh t).hasDerivAt) hi' hj hi
  simp only [mul_assoc, integral_const_mul] at he
  rw [neg_mul]
  exact he

def decayConstant (h : ℝ → ℂ) : ℝ :=
  (∫ t, ‖h t‖) + ∫ t, ‖deriv (deriv h) t‖

theorem decayConstant_nonneg (h : ℝ → ℂ) : 0 ≤ decayConstant h :=
  add_nonneg (integral_nonneg fun _ => norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _)

theorem norm_laplace_le_mass (hc : Continuous h) (hs : HasCompactSupport h) (z : ℂ) (d : ℝ)
    (hd : ∀ t ∈ tsupport h, z.re * t ≤ d) :
    ‖laplace h z‖ ≤ (∫ t, ‖h t‖) * Real.exp d := by
  rw [laplace, ← integral_mul_const]
  refine norm_integral_le_of_norm_le ((hc.integrable_of_hasCompactSupport hs).norm.mul_const _)
    (ae_of_all _ fun t => ?_)
  rw [norm_mul, mul_comm, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  by_cases ht : t ∈ tsupport h
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hd t ht)) (norm_nonneg _)
  · rw [image_eq_zero_of_notMem_tsupport ht, norm_zero, zero_mul, zero_mul]

theorem norm_laplace_le_of_tsupport (hc : ContDiff ℝ ∞ h) (hs : HasCompactSupport h)
    (z : ℂ) (d : ℝ) (hd : ∀ t ∈ tsupport h, z.re * t ≤ d) :
    ‖laplace h z‖ ≤ decayConstant h * Real.exp d / (1 + z.im ^ 2) := by
  have hc' := (contDiff_infty_iff_deriv.mp hc).2
  have hc'' := (contDiff_infty_iff_deriv.mp hc').2
  have h₂ := norm_laplace_le_mass hc''.continuous hs.deriv.deriv z d
    (fun t ht => hd t (tsupport_deriv_subset (tsupport_deriv_subset ht)))
  rw [laplace_deriv hc' hs.deriv, laplace_deriv hc hs, norm_mul, norm_mul, norm_neg,
    ← mul_assoc, ← sq] at h₂
  have hle : z.im ^ 2 ≤ ‖z‖ ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm z) 2
  rw [le_div_iff₀ (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)), mul_comm,
    add_mul, one_mul, decayConstant, add_mul]
  exact add_le_add (norm_laplace_le_mass hc.continuous hs z d hd)
    ((mul_le_mul_of_nonneg_right hle (norm_nonneg _)).trans h₂)

theorem norm_laplace_le (hc : ContDiff ℝ ∞ h) (hs : HasCompactSupport h) {a b : ℝ}
    (hsub : tsupport h ⊆ Set.Icc a b) (z : ℂ) (d : ℝ)
    (hd : ∀ t ∈ Set.Icc a b, z.re * t ≤ d) :
    ‖laplace h z‖ ≤ decayConstant h * Real.exp d / (1 + z.im ^ 2) :=
  norm_laplace_le_of_tsupport hc hs z d (fun t ht => hd t (hsub ht))

end QFTModel.ONModel3D.StatisticalMechanics.Prism.Sampling
end
end
