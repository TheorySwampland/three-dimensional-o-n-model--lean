module

public import ONModel3D.QuantumFieldTheory.Infrastructure.Field.CorrelationFunction.Distribution
public import QFTInfra.Foundation.Minkowski
public import QFTInfra.Foundation.TestFunction
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Positive energy in difference coordinates

Translation invariance removes one point. A test on n+1 insertions gives
a function of n successive differences by integration over the basepoint.
R5 places the Fourier support of the resulting reduced distribution in the
product of n closed future cones. The Fourier pairing is Euclidean.
[Convention and support condition](https://github.com/xiyin137/OSreconstruction/blob/cf0904e34a7c146a9f312f601e3707dca4a87697/os-reconstruction/verification/comparator/Definitions.lean#L99-L143).
-/

/-
Adapted from OSReconstruction, verification/comparator/Definitions.lean,
revision cf0904e34a7c146a9f312f601e3707dca4a87697.
Copyright (c) 2025 ModularPhysics Contributors. All rights reserved.
Released under Apache 2.0 license. The transform acts on the common joint test space.
-/

@[expose] public section
noncomputable section
namespace QFTInfra.Axiom.Wightman

open QFTInfra.Field.CorrelationFunction

open QFTInfra.Foundation
open QFTInfra.Foundation.Minkowski MeasureTheory

/-- Flatten the insertion and spacetime labels without changing their order. -/
def jointCoordinates (d n : ℕ) : Config d n ≃ₗ[ℝ] (Fin n × Fin (d + 1) → ℝ) where
  toFun x p := x p.1 p.2
  invFun x i μ := x (i, μ)
  left_inv _ := rfl
  right_inv _ := funext fun ⟨_, _⟩ => rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Euclidean coordinates for the Fourier transform on all n points. -/
def fourierCoordinates (d n : ℕ) :
    Config d n ≃L[ℝ] EuclideanSpace ℝ (Fin n × Fin (d + 1)) :=
  (jointCoordinates d n).toContinuousLinearEquiv.trans
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n × Fin (d + 1) => ℝ)).symm

/-- The Schwartz Fourier transform with phase exp(−2πi x·p). -/
def fourierTest {d n : ℕ} (f : Test d n) : Test d n :=
  let e := fourierCoordinates d n
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e
    (SchwartzMap.fourierTransformCLM ℂ
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm f))

/-- Integrate out the common translation of n+1 points. The remaining
variables are successive differences ξⱼ = xⱼ₊₁ − xⱼ. -/
def integrateBasepoint {d n : ℕ} (f : Test d (n + 1)) (ξ : Config d n) : ℂ :=
  ∫ a : Point d, f (fun k μ => a μ + ∑ j : Fin k.val,
    ξ ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ k.isLt)⟩ μ)

/-- Positive energy in successive difference variables. The reduced
distribution w represents W at order n+1 after integration in the basepoint.
Its Fourier transform vanishes off the product of closed future cones. -/
def SpectralSupport {d : ℕ} (W : NPointFamily d) : Prop :=
  ∀ n, ∃ w : Test d n → ℂ, Continuous w ∧ IsLinearMap ℂ w ∧
    (∀ f : Test d (n + 1), ∃ g : Test d n,
      (∀ ξ, g ξ = integrateBasepoint f ξ) ∧ W (n + 1) f = w g) ∧
    (∀ φ : Test d n, (∀ q, φ q ≠ 0 → ∃ k, q k ∉ closedFutureCone d) →
      w (fourierTest φ) = 0)

/-- Positive energy for each ordered component list, in successive
difference variables with the same Fourier convention as the scalar axiom. -/
def JointSpectralSupport {d : ℕ} {Label : Type*} (W : JointDistribution d Label) : Prop :=
  ∀ (n : ℕ) (l : Fin (n + 1) → Label), ∃ w : Test d n →L[ℂ] ℂ,
    (∀ f : Test d (n + 1), ∃ g : Test d n,
      (∀ ξ, g ξ = integrateBasepoint f ξ) ∧ W (n + 1) l f = w g) ∧
    (∀ φ : Test d n, (∀ q, φ q ≠ 0 → ∃ k, q k ∉ closedFutureCone d) →
      w (fourierTest φ) = 0)

end QFTInfra.Axiom.Wightman
end
