module

public import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.Tactic

/-! Event probabilities under a real exponential tilt. The upper
bound on the exponent can be restricted to the event, while the
partition function only needs a lower bound. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Selected

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Ω → ℝ} {E : Set Ω} {u v B : ℝ}

theorem tilted_bound (hi : Integrable (fun x => Real.exp (F x)) μ)
    (hE : MeasurableSet E) (hu : ∀ x ∈ E, F x ≤ u) (hv : 0 < v)
    (h : v ≤ ∫ x, Real.exp (F x) ∂μ) :
    (μ.tilted F).real E ≤ μ.real E * (Real.exp u / v) := by
  rw [measureReal_def,tilted_apply_eq_ofReal_integral' _ hE,integral_div,
    ENNReal.toReal_ofReal (div_nonneg (integral_nonneg fun _ => (Real.exp_pos _).le)
      (hv.le.trans h)),← mul_div_assoc]
  refine div_le_div₀ (mul_nonneg measureReal_nonneg (Real.exp_pos _).le) ?_ hv h
  have hs := setIntegral_mono_on hi.integrableOn
    (integrable_const (Real.exp u)).integrableOn hE fun x hx => Real.exp_le_exp.mpr (hu x hx)
  rwa [setIntegral_const,smul_eq_mul] at hs

/-- A perturbation bounded by B in absolute value costs at most twice
that amount in the exponent, uniformly over all events. -/
theorem perturb (hF : Measurable F) (hb : ∀ x, |F x| ≤ B) (hE : MeasurableSet E) :
    (μ.tilted F).real E ≤ μ.real E * Real.exp (2*B) := by
  have hi : Integrable (fun x => Real.exp (F x)) μ := by
    refine (integrable_const (Real.exp B)).mono' hF.exp.aestronglyMeasurable
      (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (abs_le.mp (hb x)).2
  have hlo := integral_mono (integrable_const (Real.exp (-B))) hi
    fun x => Real.exp_le_exp.mpr (abs_le.mp (hb x)).1
  rw [integral_const,probReal_univ,one_smul] at hlo
  rw [show 2*B = B - -B by ring,Real.exp_sub]
  exact tilted_bound hi hE (fun x _ => (abs_le.mp (hb x)).2) (Real.exp_pos _) hlo

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Selected
