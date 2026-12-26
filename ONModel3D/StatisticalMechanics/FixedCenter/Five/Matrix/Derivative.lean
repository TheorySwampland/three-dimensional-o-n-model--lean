module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Matrix.Mix
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic

/-! Differentiation of matrix inverses and traces along real curves. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Linear

open Matrix
open scoped Matrix.Norms.Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {f : ℝ → Matrix ι ι ℝ} {F : Matrix ι ι ℝ} {s : ℝ}

omit [DecidableEq ι] in
theorem hasDerivAt_trace (hf : HasDerivAt f F s) :
    HasDerivAt (fun t => (f t).trace) F.trace s :=
  (Matrix.traceLinearMap ι ℝ ℝ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hf

theorem hasDerivAt_inv (hf : HasDerivAt f F s) (hu : IsUnit (f s).det) :
    HasDerivAt (fun t => (f t)⁻¹) (-((f s)⁻¹ * F * (f s)⁻¹)) s := by
  have h := (Matrix.isUnit_iff_isUnit_det _).mpr hu
  have hinv := hasFDerivAt_ringInverse (𝕜 := ℝ) h.unit
  rw [← Ring.inverse_unit, h.unit_spec] at hinv
  simpa only [Function.comp_def, nonsing_inv_eq_ringInverse, _root_.neg_apply,
    ContinuousLinearMap.mulLeftRight_apply] using! hinv.comp_hasDerivAt s hf

theorem hasDerivAt_mix (L : Matrix ι ι ℝ) (s : ℝ) : HasDerivAt (mix L) (L - 1) s := by
  have h := hasDerivAt_id' s
  unfold mix
  simpa [Pi.add_def, sub_eq_neg_add] using!
    ((h.const_sub 1).smul_const (1 : Matrix ι ι ℝ)).add (h.smul_const L)

theorem hasDerivAt_inv_mix {L : Matrix ι ι ℝ} (hu : IsUnit (mix L s).det) :
    HasDerivAt (fun t => (mix L t)⁻¹)
      ((mix L s)⁻¹ * (1 - L) * (mix L s)⁻¹) s := by
  rw [← neg_sub, Matrix.mul_neg, Matrix.neg_mul]
  exact hasDerivAt_inv (hasDerivAt_mix L s) hu

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Linear
