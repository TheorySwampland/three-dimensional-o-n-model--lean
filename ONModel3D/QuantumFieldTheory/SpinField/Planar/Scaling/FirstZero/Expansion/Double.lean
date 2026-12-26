module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Generator
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ChargeTaylor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! Expand the two magnetic sources separately. The sum of the norms
at each field is exactly the exponential of the two source norms,
so one exponential moment suffices for termwise integration. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero

open Critical Collision MeasureTheory Filter
open scoped ComplexConjugate

private def term (A : Source) (t : ℂ) (j : ℕ × ℕ) (ω : Field 2) :=
  ((t * magnetic ω (A 0)) ^ j.1 / j.1.factorial) *
    ((t * conj (magnetic ω (A 1))) ^ j.2 / j.2.factorial)

private theorem term_norm (A : Source) (t : ℂ) (ω : Field 2) :
    HasSum (fun j => ‖term A t j ω‖)
      (Real.exp (‖t‖ * (‖magnetic ω (A 0)‖ + ‖magnetic ω (A 1)‖))) := by
  rw [mul_add, Real.exp_add]
  simp only [term, norm_mul, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_conj]
  exact (exp_series _).mul (exp_series _)
    ((exp_series _).summable.mul_of_nonneg (exp_series _).summable
      (fun _ => by positivity) (fun _ => by positivity))

private theorem term_sum (A : Source) (t : ℂ) (ω : Field 2) :
    HasSum (fun j => term A t j ω) (Complex.exp (t * amplitude A ω)) := by
  rw [amplitude, mul_add, Complex.exp_add]
  exact (AngularCharge.cexp_series _).mul (AngularCharge.cexp_series _)
    (term_norm A t ω).summable.of_norm

private theorem term_integral (μ : FieldLaw 2) (A : Source) (t : ℂ) (j : ℕ × ℕ) :
    (∫ ω, term A t j ω ∂μ.toMeasure) =
      moment μ (List.replicate j.1 (A 0)) (List.replicate j.2 (A 1)) *
        (t ^ j.1 / j.1.factorial * (t ^ j.2 / j.2.factorial)) := by
  rw [moment, ← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [term, List.map_replicate, List.prod_replicate, map_pow, mul_pow]
  ring

theorem hasSum_generator_double {μ : FieldLaw 2} {A : Source} {t : ℂ}
    (hi : Integrable (fun ω => Real.exp (‖t‖ *
      (‖magnetic ω (A 0)‖ + ‖magnetic ω (A 1)‖))) μ.toMeasure) :
    HasSum (fun j : ℕ × ℕ =>
      moment μ (List.replicate j.1 (A 0)) (List.replicate j.2 (A 1)) *
        (t ^ j.1 / j.1.factorial * (t ^ j.2 / j.2.factorial))) (generator μ A t) := by
  simp_rw [← term_integral]
  refine hasSum_integral_of_dominated_convergence (fun j ω => ‖term A t j ω‖)
    (fun j => ?_) (fun _ => Eventually.of_forall fun _ => le_rfl)
    (Eventually.of_forall fun ω => (term_norm A t ω).summable) ?_
    (Eventually.of_forall fun ω => term_sum A t ω)
  · have h₀ : Continuous (fun ω : Field 2 => t * magnetic ω (A 0)) :=
      continuous_const.mul (continuous_magnetic (A 0))
    have h₁ : Continuous (fun ω : Field 2 => t * conj (magnetic ω (A 1))) :=
      continuous_const.mul (Complex.continuous_conj.comp (continuous_magnetic (A 1)))
    exact (((h₀.pow j.1).div_const _).mul ((h₁.pow j.2).div_const _)).aestronglyMeasurable
  · simp_rw [fun ω => (term_norm A t ω).tsum_eq]
    exact hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero
end
