module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.ReflectionKernel
import Mathlib.Algebra.QuadraticDiscriminant

/-! Cauchy–Schwarz for the exponential kernel used by the double-angle
change of variables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace ReflectionKernel

open DotKernel

variable {X I : Type*} [TopologicalSpace X] [CompactSpace X] [Fintype I] {β : ℝ}

theorem pairing_smul_left (L M : C(X,ℝ) →L[ℝ] ℝ) (K : C(X,C(X,ℝ))) (t : ℝ) :
    pairing (t • L) M K = t * pairing L M K := rfl

theorem pairing_smul_right (L M : C(X,ℝ) →L[ℝ] ℝ) (K : C(X,C(X,ℝ))) (t : ℝ) :
    pairing L (t • M) K = t * pairing L M K := by
  have he : ContinuousLinearMap.compLeftContinuous ℝ X (t • M) K =
      t • ContinuousLinearMap.compLeftContinuous ℝ X M K := by
    ext x
    rfl
  rw [pairing,he,map_smul,smul_eq_mul]
  rfl

theorem pairing_sq_le (hβ : 0 ≤ β) (a : I → C(X,ℝ)) (L M : C(X,ℝ) →L[ℝ] ℝ)
    (he : pairing M L (exponential β a) = pairing L M (exponential β a)) :
    pairing L M (exponential β a) ^ 2 ≤
      pairing L L (exponential β a) * pairing M M (exponential β a) := by
  let K := exponential β a
  have h (t : ℝ) : 0 ≤ pairing L L K * (t*t) + (-2 * pairing L M K) * t + pairing M M K := by
    have hn := nonneg hβ a (t • L - M)
    rw [both_sub,pairing_smul_left,pairing_smul_right,pairing_smul_left,pairing_smul_right,he] at hn
    unfold K
    linarith only [hn]
  have hd := discrim_le_zero h
  unfold discrim K at hd
  linarith only [hd]

variable [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]

theorem integral_sq_le (ρ : Measure X) [IsFiniteMeasure ρ] (hβ : 0 ≤ β) (a : I → C(X,ℝ))
    (f g : C(X,ℝ)) :
    integral ρ β a a f g ^ 2 ≤ integral ρ β a a f f * integral ρ β a a g g := by
  have he := pairing_sq_le hβ a (functional ρ f (ContinuousMap.id X))
    (functional ρ g (ContinuousMap.id X))
  simp only [pairing_functional] at he
  exact he (integral_comm ρ β a a g f)

end ReflectionKernel

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
