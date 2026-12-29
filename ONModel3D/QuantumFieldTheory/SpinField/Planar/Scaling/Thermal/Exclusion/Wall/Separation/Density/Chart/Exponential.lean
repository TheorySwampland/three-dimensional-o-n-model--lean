module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Realization
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Identify.Exponential
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Regular
import Mathlib.Tactic.Linarith

/-! Exponential and polynomial moments of a single compactly supported field reading in the realized law. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Chart

open MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {u : ℕ → ℕ} {Q : FieldLaw 2}

theorem exp_square (h : Realizes ν S p u Q) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (f : SpinTest 2) (hf : HasCompactSupport ⇑f) (t : ℝ) :
    MemLp (fun ω : Field 2 => Real.exp |t * ω f|) 2 Q.toMeasure := by
  have hm := FirstZero.cluster_regular hν hS hp h.cluster
  have hu := FirstZero.Identify.integrable_eval hm f hf (2*t)
  refine (memLp_two_iff_integrable_sq
    ((Real.continuous_exp.comp (continuous_const.mul (continuous_eval_const f)).abs).aestronglyMeasurable)).mpr ?_
  change Integrable (fun ω : Field 2 => Real.exp |t * ω f| ^ 2) Q.toMeasure
  simpa only [mul_assoc,abs_mul,abs_of_pos (show (0:ℝ) < 2 by norm_num),
    show ∀ x : ℝ, Real.exp (2*x) = (Real.exp x)^2 from
      fun x => by rw [two_mul,Real.exp_add,sq]] using hu

theorem pow_square (h : Realizes ν S p u Q) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (f : SpinTest 2) (hf : HasCompactSupport ⇑f) (n : ℕ) :
    MemLp (fun ω : Field 2 => ω f ^ n) 2 Q.toMeasure := by
  refine (exp_square h hν hS hp f hf n).mono'
    ((continuous_eval_const f).pow n).aestronglyMeasurable (.of_forall fun ω => ?_)
  change ‖ω f ^ n‖ ≤ Real.exp |(n:ℝ) * ω f|
  rw [Real.norm_eq_abs,abs_pow,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ n from Nat.cast_nonneg n),Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (abs_nonneg _) (by linarith only [Real.add_one_le_exp |ω f|]) n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Chart
end
