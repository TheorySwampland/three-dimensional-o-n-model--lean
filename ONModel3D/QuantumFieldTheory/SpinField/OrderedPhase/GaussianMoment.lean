module

public import Mathlib.Probability.Distributions.Gaussian.Basic
import NonGaussianQFT.GaussianMoment
import UniqueCFT.Field.MomentDeterminationBound
import Mathlib.Probability.Moments.IntegrableExpMul
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-! A centered real reading with the Wick recurrence has Gaussian law.
Matching the moments first gives the Wick bound at every real frequency.
The resulting absolutely convergent characteristic series determines the
measure, including when its second moment is zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open MeasureTheory ProbabilityTheory
open scoped NNReal
open ConstructiveQFT.Model.Ising3D.ScalingLimit (gaussianReal_zero_moment_add_two)

variable {ρ : Measure ℝ} [IsProbabilityMeasure ρ]

private theorem gaussian_even_moment (v : ℝ≥0) (n : ℕ) :
    (∫ x : ℝ, x^(2*n) ∂gaussianReal 0 v) =
      ((2*n).factorial : ℝ) / (2^n * (n.factorial : ℝ)) * (v : ℝ)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,gaussianReal_zero_moment_add_two,ih,
      Nat.factorial_succ (2*n+1),Nat.factorial_succ (2*n),Nat.factorial_succ n]
    push_cast
    rw [pow_succ,pow_succ]
    field_simp
    ring

private theorem characteristic_series_of_gaussian_moments (v : ℝ≥0)
    (hI : ∀ n : ℕ, Integrable (fun x : ℝ => x^n) ρ)
    (h : ∀ n : ℕ, (∫ x : ℝ, x^n ∂ρ) = ∫ x : ℝ, x^n ∂gaussianReal 0 v) (t : ℝ) :
    HasSum (fun n : ℕ => Complex.ofReal (t^n * ∫ x : ℝ, x^n ∂gaussianReal 0 v) *
      Complex.I ^ n / (n.factorial : ℂ)) (charFun ρ t) := by
  have hb : UniqueCFT.HasWickMomentBound ρ (fun x => t * x) (t^2 * (v : ℝ)) := by
    intro n
    simp only [mul_pow,integral_const_mul,h,gaussian_even_moment]
    rw [pow_mul]
    exact le_of_eq (by ring)
  have hm : Measurable (fun x : ℝ => t * x) := measurable_const.mul measurable_id
  have hi (n : ℕ) : Integrable (fun x => (t*x)^(2*n)) ρ := by
    simp only [mul_pow]
    exact (hI _).const_mul _
  have hs := UniqueCFT.hasSum_characteristic_of_integrable_exp_abs hm
    (hb.integrable_exp_abs hm hi)
  simpa only [charFun_apply_real,Complex.ofReal_mul,mul_pow,integral_const_mul,h] using hs

theorem eq_gaussianReal_of_moments (v : ℝ≥0)
    (hI : ∀ n : ℕ, Integrable (fun x : ℝ => x^n) ρ)
    (h : ∀ n : ℕ, (∫ x : ℝ, x^n ∂ρ) = ∫ x : ℝ, x^n ∂gaussianReal 0 v) :
    ρ = gaussianReal 0 v := by
  have hg : (0 : ℝ) ∈ interior (integrableExpSet id (gaussianReal 0 v)) := by simp
  apply Measure.ext_of_charFun
  funext t
  exact (characteristic_series_of_gaussian_moments v hI h t).unique
    (characteristic_series_of_gaussian_moments v
      (fun n => integrable_pow_of_mem_interior_integrableExpSet hg n) (fun _ => rfl) t)

theorem isGaussian_of_moment_recurrence
    (hI : ∀ n : ℕ, Integrable (fun x : ℝ => x^n) ρ)
    (hm : (∫ x, x ∂ρ) = 0)
    (hr : ∀ n : ℕ, (∫ x : ℝ, x^(n+2) ∂ρ) =
      (n+1 : ℝ) * (∫ x : ℝ, x^2 ∂ρ) * ∫ x : ℝ, x^n ∂ρ) : IsGaussian ρ := by
  let v : ℝ≥0 := ⟨∫ x : ℝ, x^2 ∂ρ,integral_nonneg fun _ => sq_nonneg _⟩
  have h (n : ℕ) : (∫ x : ℝ, x^n ∂ρ) = ∫ x : ℝ, x^n ∂gaussianReal 0 v := by
    induction n using Nat.twoStepInduction with
    | zero => simp
    | one => simpa only [pow_one,integral_id_gaussianReal] using hm
    | more n ih _ =>
      rw [hr,gaussianReal_zero_moment_add_two,ih]
      change (n+1 : ℝ) * (v : ℝ) * _ = _
      ring
  rw [eq_gaussianReal_of_moments v hI h]
  infer_instance

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
