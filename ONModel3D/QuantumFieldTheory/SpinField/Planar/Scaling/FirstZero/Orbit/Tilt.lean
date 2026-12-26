module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Definition
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Linear exponential moments dominate the integrand on each disk.
One extra unit in the exponent absorbs the factor from differentiating
in the complex parameter. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit

open Filter MeasureTheory
open scoped Topology

private theorem tilt_bound (x y : ℝ) {s : ℂ} {R : ℝ} (hr : 1 ≤ R) (hs : ‖s‖ ≤ R) :
    ‖Complex.exp ((x : ℂ) + s * (y : ℂ))‖ ≤ Real.exp (R * (|x| + |y|)) := by
  refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, mul_add]
  exact add_le_add (le_mul_of_one_le_left (abs_nonneg _) hr)
    (mul_le_mul_of_nonneg_right hs (abs_nonneg _))

theorem entire_tilt {μ : FieldLaw 2} {X Y : Field 2 → ℝ}
    (hx : Continuous X) (hy : Continuous Y)
    (hi : ∀ r : ℝ, Integrable (fun ω => Real.exp (r * (|X ω| + |Y ω|))) μ.toMeasure) :
    Differentiable ℂ (fun s : ℂ =>
      ∫ ω, Complex.exp ((X ω : ℂ) + s * (Y ω : ℂ)) ∂μ.toMeasure) := by
  intro z
  let F (s : ℂ) (ω : Field 2) := Complex.exp ((X ω : ℂ) + s * (Y ω : ℂ))
  let D (s : ℂ) (ω : Field 2) := F s ω * (Y ω : ℂ)
  have hF (s : ℂ) : Continuous (F s) :=
    ((Complex.continuous_ofReal.comp hx).add
      (continuous_const.mul (Complex.continuous_ofReal.comp hy))).cexp
  have hd (s : ℂ) (ω : Field 2) : HasDerivAt (fun t => F t ω) (D s ω) s := by
    simpa only [F, D, one_mul] using
      (((hasDerivAt_id' s).mul_const (Y ω : ℂ)).const_add (X ω : ℂ)).cexp
  let R := ‖z‖ + 1
  have hr : 1 ≤ R := le_add_of_nonneg_left (norm_nonneg z)
  have hu : {s : ℂ | ‖s‖ ≤ R} ∈ 𝓝 z :=
    (continuous_norm.tendsto z).eventually_le_const (lt_add_one _)
  have hz := (hi R).mono' (hF z).aestronglyMeasurable
    (Eventually.of_forall fun ω => tilt_bound (X ω) (Y ω) hr (lt_add_one ‖z‖).le)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ.toMeasure) (F := F)
    (F' := D) hu (Eventually.of_forall fun s => (hF s).aestronglyMeasurable) hz
    ((hF z).mul (Complex.continuous_ofReal.comp hy)).aestronglyMeasurable ?_ (hi (R+1))
    (Eventually.of_forall fun ω s _ => hd s ω)).2.differentiableAt
  refine Eventually.of_forall fun ω s hs => ?_
  unfold D
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, add_mul, one_mul, Real.exp_add]
  refine mul_le_mul (tilt_bound (X ω) (Y ω) hr hs) ?_ (abs_nonneg _) (Real.exp_pos _).le
  exact (le_add_of_nonneg_left (abs_nonneg _)).trans
    ((lt_add_one _).le.trans (Real.add_one_le_exp _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit
