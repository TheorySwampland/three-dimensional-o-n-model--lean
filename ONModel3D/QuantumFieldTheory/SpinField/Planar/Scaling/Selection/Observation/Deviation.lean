module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Orbit

/-! Recover the factor removed by probe normalization. The deviation of the
pulled law differs from the probe gain by the relative cell volume. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation

open Critical NonGaussian MeasureTheory
open Speed (spacing)
open Equator.Orbit

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {μ : FieldLaw 2} (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p)

include hν hS hp hμ

theorem hasDerivAt_deviation (d : ℝ) :
    HasDerivAt (fun t => deviation p (pullLaw (spacing t) μ))
      (deviation p (pullLaw (spacing d) μ) * (rate (timeAct p d μ) p + 3)) d := by
  have he (t : ℝ) : Real.exp (Real.log (gain p (spacing t) μ) + 3 * t) =
      deviation p (pullLaw (spacing t) μ) := by
    have h := deviation_pull_pos hp (cluster_unit hν hS hp hμ).1 (spacing t)
    rw [gain, Real.log_mul (pow_ne_zero 3 (spacing t).property.ne') h.ne',
      Real.log_pow, show Real.log (spacing t).val = -t from Real.log_exp _]
    push_cast
    rw [show 3 * -t + Real.log (deviation p (pullLaw (spacing t) μ)) + 3 * t =
      Real.log (deviation p (pullLaw (spacing t) μ)) by ring, Real.exp_log h]
  simpa only [mul_one, he] using!
    ((hasDerivAt_log_gain hν hS hp hμ d).fun_add ((hasDerivAt_id' d).const_mul 3)).exp

theorem hasDerivAt_deviation_pow (n : ℕ) (d : ℝ) :
    HasDerivAt (fun t => deviation p (pullLaw (spacing t) μ) ^ n)
      (n * (rate (timeAct p d μ) p + 3) * deviation p (pullLaw (spacing d) μ) ^ n) d := by
  refine ((hasDerivAt_deviation hν hS hp hμ d).fun_pow n).congr_deriv ?_
  cases n with
  | zero => simp
  | succ n => rw [Nat.succ_sub_one, pow_succ]; ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation
