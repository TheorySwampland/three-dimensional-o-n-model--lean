module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.RecordMap
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring

/-! Continuity in the inclination parameter for longitudinal-zero/proof.md,
lines 124–128. The linear map acts only on fixed coordinate monomials.
All parameter dependence is in the scalar coefficients of finite sums. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal

variable {N : ℕ+} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem observedAxis_pow (x y : Fin N) (c d : ℝ) (k : ℕ) :
    observedAxis x y c d ^ k = ∑ i ∈ Finset.range (k + 1),
      (c^i * d^(k-i) * (k.choose i : ℝ)) • (axisValue x ^ i * axisValue y ^ (k-i)) := by
  funext s
  rw [Pi.pow_apply, observedAxis, add_pow, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, Pi.mul_apply, Pi.pow_apply, smul_eq_mul, axisValue, mul_pow]
  ring

theorem continuous_signalMap (W : (Spin N → ℝ) →ₗ[ℝ] E) (x y : Fin N) (a : Fin 4 → ℝ) :
    Continuous (fun c : ℝ => signalMap W (observedAxis x y c (Real.sqrt (1-c^2))) a) := by
  simp only [signalMap_apply, cubicReading_sum, observedAxis_pow, map_sum, map_smul]
  refine continuous_finsetSum _ fun k _ => continuous_const.smul ?_
  refine continuous_finsetSum _ fun i _ => Continuous.smul ?_ continuous_const
  exact ((continuous_id.pow i).mul
    ((continuous_const.sub (continuous_id.pow 2)).sqrt.pow (k.val-i))).mul continuous_const

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal
end
