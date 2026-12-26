module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Entropy
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! Choosing the test phase by the argument of a complex prediction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word

open PhaseDiagram MeasureTheory

def align (z : ℂ) : Circle := (Circle.exp (Complex.arg z))⁻¹

theorem measurable_align : Measurable align :=
  (Circle.exp.continuous.measurable.comp Complex.measurable_arg).inv

theorem mul_align (z : ℂ) : z * (align z : ℂ) = ‖z‖ := by
  have h : (‖z‖ : ℂ) * (Circle.exp (Complex.arg z) : ℂ) = z := by
    rw [Circle.coe_exp]
    exact Complex.norm_mul_exp_arg_mul_I z
  exact (congrArg (fun w : ℂ => w * (align z : ℂ)) h.symm).trans (by
    simp only [align, mul_assoc, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, mul_one])

variable {V J : Type} [Fintype V] [Fintype J] (ν : Measure (V → Circle))

def prediction (p : XY.Charge V) : ℂ := ∫ θ, (p θ : ℂ) ∂ν

omit [Fintype V] in
theorem prediction_le [IsProbabilityMeasure ν] (p : XY.Charge V) : ‖prediction ν p‖ ≤ 1 := by
  have h : ∀ᵐ θ ∂ν, ‖(p θ : ℂ)‖ ≤ 1 := ae_of_all _ fun θ => (Circle.norm_coe _).le
  simpa only [prediction, probReal_univ, mul_one] using norm_integral_le_of_norm_le_const h

variable [IsFiniteMeasure ν]

theorem integral_real (p : XY.Charge V) (v : Circle) :
    (∫ θ, XY.re (p θ * v) ∂ν) = (prediction ν p * (v : ℂ)).re := by
  have hi : Integrable (fun θ => (p θ : ℂ) * (v : ℂ)) ν :=
    ((continuous_subtypeVal.comp (map_continuous p)).mul continuous_const).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [prediction, ← integral_mul_const]
  exact integral_re hi

theorem integral_aligned (ξ : J → XY.Charge V) (b : J → ℝ) :
    (∫ θ, score ξ b (fun j => align (prediction ν (ξ j))) θ ∂ν) =
      ∑ j, b j * ‖prediction ν (ξ j)‖ := by
  let v := fun j => align (prediction ν (ξ j))
  have hi (j : J) : Integrable (fun θ => b j * XY.re (ξ j θ * v j)) ν :=
    (continuous_const.mul (XY.realTest (ξ j) (v j)).continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [show (fun j => align (prediction ν (ξ j))) = v from rfl]
  unfold score
  rw [integral_finsetSum _ fun j _ => hi j]
  simp only [integral_const_mul, integral_real, v, mul_align, Complex.ofReal_re]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word
end
