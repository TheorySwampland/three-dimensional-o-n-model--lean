module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.NewtonContinuity
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.NewtonPointPole
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Laplace
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport

/-! The Newton pairing inverts the negative Laplacian on every pair of real
Schwartz tests, without compact support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Amplitude

open MeasureTheory QFTInfra.Foundation
open QuantumFieldTheory.SpinField QuantumFieldTheory.SpinField.OrderedPhase
open Critical (RealTest)

theorem newtonPair_negativeLaplace (f g : RealTest) :
    newtonPair f (negativeLaplace g) = ∫ x, f x * g x := by
  have hl : Continuous fun g : RealTest => newtonPair f (negativeLaplace g) := by
    simp only [← Wick.negativeLaplaceCLM_apply]
    exact (continuous_newtonPair_right f).comp Wick.negativeLaplaceCLM.continuous
  have hr : Continuous fun g : RealTest => ∫ x, f x * g x :=
    ((SchwartzMap.integralCLM ℝ volume).comp
      (SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ) f)).continuous
  refine SchwartzMap.dense_hasCompactSupport.induction
    (P := fun g => newtonPair f (negativeLaplace g) = ∫ x, f x * g x) ?_ (isClosed_eq hl hr) g
  intro g hg
  rw [newtonPair_symm, newtonPair, integral_negativeLaplace_newton_pair g f hg]
  exact integral_congr_ae (.of_forall fun x => mul_comm _ _)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Amplitude
end
