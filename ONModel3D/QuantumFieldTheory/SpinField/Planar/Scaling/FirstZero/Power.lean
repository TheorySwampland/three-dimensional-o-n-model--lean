module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Convergence.Bound
public import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! The factorial majorant gives an entire series in the squared
amplitude. Its growth constant is the mutual two-point moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero

open Collision FormalMultilinearSeries

def series (μ : FieldLaw 2) (A : Source) (w : ℂ) : ℂ :=
  ∑' k, coefficient μ A k * w ^ k

variable {μ : FieldLaw 2} {A : Source}

private theorem term_bound (hm : RegularLaw μ) (ha : Valid A) (w : ℂ) (k : ℕ) :
    ‖coefficient μ A k * w ^ k‖ ≤
      (‖moment μ [A 0] [A 1]‖ * ‖w‖) ^ k / (k.factorial : ℝ) := by
  rw [norm_mul, norm_pow, mul_pow, ← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right (coefficient_bound hm ha k) (by positivity)

theorem series_hasSum (hm : RegularLaw μ) (ha : Valid A) (w : ℂ) :
    HasSum (fun k => coefficient μ A k * w ^ k) (series μ A w) :=
  (Summable.of_norm_bounded (Real.summable_pow_div_factorial _) (term_bound hm ha w)).hasSum

theorem series_bound (hm : RegularLaw μ) (ha : Valid A) (w : ℂ) :
    ‖series μ A w‖ ≤ Real.exp (‖moment μ [A 0] [A 1]‖ * ‖w‖) := by
  rw [Real.exp_eq_exp_ℝ]
  exact (series_hasSum hm ha w).norm_le_of_bounded (NormedSpace.expSeries_div_hasSum_exp _)
    (term_bound hm ha w)

private theorem expansion {f : ℂ → ℂ} {c : ℕ → ℂ}
    (h : ∀ w : ℂ, HasSum (fun k => c k * w ^ k) (f w)) :
    HasFPowerSeriesOnBall f (ofScalars ℂ c) 0 ⊤ where
  r_le := by
    refine le_of_eq ((ofScalars ℂ c).radius_eq_top_of_summable_norm fun r => ?_).symm
    have hr : ‖(r:ℝ)‖ = (r:ℝ) := Real.norm_of_nonneg r.property
    simpa only [norm_mul, norm_pow, Complex.norm_real, hr, ofScalars_norm] using
      (h ((r:ℝ) : ℂ)).summable.norm
  r_pos := by simp
  hasSum := by
    intro w _
    rw [zero_add, ofScalars_apply_eq']
    exact h w

theorem series_power (hm : RegularLaw μ) (ha : Valid A) :
    HasFPowerSeriesOnBall (series μ A) (ofScalars ℂ (coefficient μ A)) 0 ⊤ :=
  expansion (series_hasSum hm ha)

theorem series_entire (hm : RegularLaw μ) (ha : Valid A) : Differentiable ℂ (series μ A) :=
  fun w => ((series_power hm ha).analyticAt_of_mem
    (Metric.mem_eball.mpr (edist_lt_top w 0))).differentiableAt

/-- Agreement with a linear exponential determines every normalized
moment, including orders zero and one. -/
theorem series_exp (hm : RegularLaw μ) (ha : Valid A) {a : ℂ}
    (he : ∀ w, series μ A w = Complex.exp (a * w)) :
    ∀ k : ℕ, coefficient μ A k = a ^ k / k.factorial := by
  have hp : HasFPowerSeriesOnBall (series μ A)
      (ofScalars ℂ (fun k => a ^ k / k.factorial)) 0 ⊤ := by
    refine expansion fun w => ?_
    rw [he, Complex.exp_eq_exp_ℂ]
    refine (NormedSpace.expSeries_div_hasSum_exp (a * w)).congr_fun fun k => ?_
    rw [mul_pow, div_mul_eq_mul_div]
  have heq := (series_power hm ha).hasFPowerSeriesAt.eq_formalMultilinearSeries hp.hasFPowerSeriesAt
  exact congrFun (ofScalars_series_injective ℂ ℂ heq)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero
end
