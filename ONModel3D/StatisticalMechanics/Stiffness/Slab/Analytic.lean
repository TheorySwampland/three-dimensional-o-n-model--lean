module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge.Operator
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Integrals of exponentials over a compact space are entire in a complex
parameter of the exponent, and the derivative is taken under the integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Slab

open MeasureTheory
open FixedCenter.Large.Charge (dotRight dotRight_apply dot)

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [R1Space X] [MeasurableSpace X]
  [BorelSpace X] [SecondCountableTopology X] {μ : Measure X} [IsFiniteMeasure μ]


omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem exp_apply (S : C(X,ℂ)) (x : X) : NormedSpace.exp S x = Complex.exp (S x) := by
  have h := NormedSpace.map_exp (ContinuousMap.evalAlgHom ℂ ℂ x) (continuous_eval_const x) S
  exact h.trans (congrFun Complex.exp_eq_exp_ℂ _).symm

/-- The derivative of a weighted exponential integral. -/
theorem hasDerivAt_weighted {A S : ℂ → C(X,ℂ)} {A' S' : C(X,ℂ)} {z : ℂ}
    (hA : HasDerivAt A A' z) (hS : HasDerivAt S S' z) :
    HasDerivAt (fun w => ∫ x, A w x * Complex.exp (S w x) ∂μ)
      (∫ x, (A' x + A z x * S' x) * Complex.exp (S z x) ∂μ) z := by
  have he : HasDerivAt (fun w => NormedSpace.exp (S w)) (NormedSpace.exp (S z) * S') z := by
    have h := (hasFDerivAt_exp (𝕂 := ℂ) (x := S z)).comp_hasDerivAt z hS
    exact h.congr_deriv (by simp only [smul_apply, one_apply_eq_self, smul_eq_mul])
  have h := (dotRight μ 1).hasFDerivAt.comp_hasDerivAt z (hA.fun_mul he)
  have hi (F : C(X,ℂ)) : dotRight μ 1 F = ∫ x, F x ∂μ := by
    rw [dotRight_apply, dot]
    simp
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_)
  · rw [hi]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [ContinuousMap.add_apply, ContinuousMap.mul_apply, exp_apply]
    ring
  · change _ = dotRight μ 1 _
    rw [hi]
    simp only [ContinuousMap.mul_apply, exp_apply]

theorem hasDerivAt_exponential {S : ℂ → C(X,ℂ)} {S' : C(X,ℂ)} {z : ℂ} (hS : HasDerivAt S S' z) :
    HasDerivAt (fun w => ∫ x, Complex.exp (S w x) ∂μ)
      (∫ x, S' x * Complex.exp (S z x) ∂μ) z := by
  have h := hasDerivAt_weighted (μ := μ) (hasDerivAt_const z (1 : C(X,ℂ))) hS
  simpa using h

theorem differentiable_exponential {S : ℂ → C(X,ℂ)} (hS : Differentiable ℂ S) :
    Differentiable ℂ fun w => ∫ x, Complex.exp (S w x) ∂μ := fun z =>
  (hasDerivAt_exponential (hS z).hasDerivAt).differentiableAt

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Slab
end
