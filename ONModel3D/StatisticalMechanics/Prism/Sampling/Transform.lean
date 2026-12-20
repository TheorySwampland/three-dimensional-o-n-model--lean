module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! The bilateral Laplace transform in an open strip and its entire
compact-support case, ising-ii/prism/sampling.md, lines 32–46. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism.Sampling

open MeasureTheory Filter
open scoped Topology

def laplace (h : ℝ → ℂ) (z : ℂ) : ℂ := ∫ t : ℝ, Complex.exp (z * (t : ℂ)) * h t

variable {h : ℝ → ℂ} {r : ℝ} {z : ℂ}

private theorem norm_cexp_le (hz : |z.re| ≤ r) (t : ℝ) :
    ‖Complex.exp (z * (t : ℂ))‖ ≤ Real.exp (r * |t|) := by
  rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  apply Real.exp_le_exp.mpr
  exact (le_abs_self _).trans ((abs_mul _ _).trans_le
    (mul_le_mul_of_nonneg_right hz (abs_nonneg _)))

private theorem continuous_cexp (z : ℂ) :
    Continuous (fun t : ℝ => Complex.exp (z * (t : ℂ))) :=
  Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

theorem integrable_laplace_of_le (hm : Measurable h)
    (hi : Integrable (fun t : ℝ => Real.exp (r * |t|) * ‖h t‖)) (hz : |z.re| ≤ r) :
    Integrable (fun t : ℝ => Complex.exp (z * (t : ℂ)) * h t) := by
  refine hi.mono' ((continuous_cexp z).measurable.mul hm).aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_cexp_le hz t) (norm_nonneg _)

theorem integrable_laplace_of_lt (hm : Measurable h)
    (hi : Integrable (fun t : ℝ => Real.exp (r * |t|) * ‖h t‖)) (hz : |z.re| < r) :
    Integrable (fun t : ℝ => Complex.exp (z * (t : ℂ)) * h t) :=
  integrable_laplace_of_le hm hi hz.le

theorem hasDerivAt_laplace (hm : Measurable h)
    (hi : Integrable (fun t : ℝ => Real.exp (r * |t|) * ‖h t‖)) (hz : |z.re| < r) :
    HasDerivAt (laplace h) (∫ t : ℝ, Complex.exp (z * (t : ℂ)) * (t : ℂ) * h t) z := by
  obtain ⟨a, hza, har⟩ := exists_between hz
  have hs : {w : ℂ | |w.re| < a} ∈ 𝓝 z :=
    (isOpen_lt Complex.continuous_re.abs continuous_const).mem_nhds hza
  have hd : 0 < r - a := sub_pos.mpr har
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun w (t : ℝ) => Complex.exp (w * (t : ℂ)) * h t)
    (F' := fun w (t : ℝ) => Complex.exp (w * (t : ℂ)) * (t : ℂ) * h t)
    hs (Eventually.of_forall fun w =>
      ((continuous_cexp w).measurable.mul hm).aestronglyMeasurable)
    (integrable_laplace_of_lt hm hi hz)
    (((continuous_cexp z).mul Complex.continuous_ofReal).measurable.mul hm).aestronglyMeasurable
    ?_ (hi.const_mul (r - a)⁻¹) ?_).2
  · refine Eventually.of_forall fun t w hw => ?_
    have hlt : |t| ≤ (r - a)⁻¹ * Real.exp ((r - a) * |t|) :=
      (le_inv_mul_iff₀ hd).mpr ((le_add_of_nonneg_right zero_le_one).trans
        (Real.add_one_le_exp _))
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    calc
      _ ≤ Real.exp (a * |t|) * ((r - a)⁻¹ * Real.exp ((r - a) * |t|)) :=
        mul_le_mul (norm_cexp_le (show |w.re| < a from hw).le t) hlt
          (abs_nonneg _) (Real.exp_pos _).le
      _ = _ := by rw [mul_left_comm, ← Real.exp_add, ← add_mul, add_sub_cancel]
  · refine Eventually.of_forall fun t w _ => ?_
    simpa only [one_mul] using
      (((hasDerivAt_id' w).mul_const (t : ℂ)).cexp.mul_const (h t))

theorem differentiableAt_laplace (hm : Measurable h)
    (hi : Integrable (fun t : ℝ => Real.exp (r * |t|) * ‖h t‖)) (hz : |z.re| < r) :
    DifferentiableAt ℂ (laplace h) z :=
  (hasDerivAt_laplace hm hi hz).differentiableAt

theorem integrable_laplace_compact (hc : Continuous h) (hs : HasCompactSupport h) (z : ℂ) :
    Integrable (fun t : ℝ => Complex.exp (z * (t : ℂ)) * h t) :=
  ((continuous_cexp z).mul hc).integrable_of_hasCompactSupport hs.mul_left

theorem differentiable_laplace_compact (hc : Continuous h) (hs : HasCompactSupport h) :
    Differentiable ℂ (laplace h) := by
  intro z
  refine differentiableAt_laplace hc.measurable ?_ (lt_add_one |z.re|)
  exact (((continuous_const.mul continuous_id.abs).rexp).mul hc.norm).integrable_of_hasCompactSupport
    hs.norm.mul_left

end QFTModel.ONModel3D.StatisticalMechanics.Prism.Sampling
end
end
