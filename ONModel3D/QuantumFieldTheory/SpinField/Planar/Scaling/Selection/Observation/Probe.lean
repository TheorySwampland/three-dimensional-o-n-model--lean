module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Word
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Compact
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp

/-! The logarithmic derivative of the probe norm is a two-point
measurement on the very same normalized field. No regular variation of
the units or uniqueness of the scaling limit enters this computation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation

open Critical NonGaussian FirstZero.Ball Filter MeasureTheory
open Speed (spacing)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest} {t : ℝ}

/-- The rate of the standard deviation, half the rate of the variance. -/
def rate (μ : FieldLaw 2) (p : RealTest) : ℝ :=
  RealWord μ (fun _ => 0) ![p, generator p]

theorem eventually_pos (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0) :
    ∀ᶠ s in atTop, 0 < probeNorm ν S p (spacing s) :=
  tendsto_spacing.eventually (probe_pos hν hS hp)

theorem hasDerivAt_variance (ν : ProbabilityMeasure (SpinConfiguration 2)) (hS : IsRawField S)
    (p : RealTest) (t : ℝ) :
    HasDerivAt (fun s => ∫ σ, (sample S 0 p s σ) ^ 2 ∂ν.toMeasure)
      (2 * rawWord ν S t (fun _ => 0) ![p, generator p]) t := by
  have h := hasDerivAt_rawWord ν hS (fun _ : Fin 2 => 0) (fun _ => p) t
  simpa [rawWord, Fin.prod_univ_two, Fin.sum_univ_two, sq, two_mul, Function.update_apply,
    mul_comm] using h

theorem hasDerivAt_norm (hS : IsRawField S) (ht : 0 < probeNorm ν S p (spacing t)) :
    HasDerivAt (fun s => probeNorm ν S p (spacing s))
      (probeNorm ν S p (spacing t) * rate (law ν S (probeUnit ν S p) (spacing t)) p) t := by
  have hp : 0 < ∫ σ, (sample S 0 p t σ) ^ 2 ∂ν.toMeasure := Real.sqrt_pos.mp ht
  refine ((hasDerivAt_variance ν hS p t).sqrt hp.ne').congr_deriv ?_
  rw [rate, word_law ν hS]
  simp only [probeUnit, dite_eq_left ht]
  change 2 * _ / (2 * probeNorm ν S p (spacing t)) = probeNorm ν S p (spacing t) *
    ((probeNorm ν S p (spacing t))⁻¹ ^ 2 * _)
  field_simp

theorem hasDerivAt_log_norm (hS : IsRawField S) (ht : 0 < probeNorm ν S p (spacing t)) :
    HasDerivAt (fun s => Real.log (probeNorm ν S p (spacing s)))
      (rate (law ν S (probeUnit ν S p) (spacing t)) p) t := by
  refine ((hasDerivAt_norm hS ht).log ht.ne').congr_deriv ?_
  exact mul_div_cancel_left₀ _ ht.ne'

theorem hasDerivAt_log_variance (hS : IsRawField S) (ht : 0 < probeNorm ν S p (spacing t)) :
    HasDerivAt (fun s => Real.log (probeNorm ν S p (spacing s) ^ 2))
      (2 * rate (law ν S (probeUnit ν S p) (spacing t)) p) t := by
  simpa only [Real.log_pow, Nat.cast_ofNat] using (hasDerivAt_log_norm hS ht).const_mul 2

theorem hasDerivAt_unit (hS : IsRawField S) (ht : 0 < probeNorm ν S p (spacing t)) :
    HasDerivAt (fun s => (probeUnit ν S p (spacing s)).val)
      (-(probeUnit ν S p (spacing t)).val * rate (law ν S (probeUnit ν S p) (spacing t)) p) t := by
  have hd := hasDerivAt_norm hS ht
  refine (hd.inv ht.ne').congr_of_eventuallyEq ?_ |>.congr_deriv ?_
  · filter_upwards [hd.continuousAt.tendsto.eventually_const_lt ht] with s hs
    simp only [probeUnit, dite_eq_left hs, Pi.inv_apply]
  · simp only [probeUnit, dite_eq_left ht]
    field_simp

theorem hasDerivAt_unit_pow (hS : IsRawField S) (ht : 0 < probeNorm ν S p (spacing t))
    (n : ℕ) :
    HasDerivAt (fun s => (probeUnit ν S p (spacing s)).val ^ n)
      (-(n : ℝ) * rate (law ν S (probeUnit ν S p) (spacing t)) p *
        (probeUnit ν S p (spacing t)).val ^ n) t := by
  refine ((hasDerivAt_unit hS ht).fun_pow n).congr_deriv ?_
  cases n with
  | zero => simp
  | succ n => rw [Nat.succ_sub_one, pow_succ]; ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation
end
