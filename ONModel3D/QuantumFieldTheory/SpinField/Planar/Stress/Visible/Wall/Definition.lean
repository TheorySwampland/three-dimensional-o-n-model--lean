module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Approximation
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # Finite-volume exterior-power estimate with two free endpoint laws -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Wall


open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian WallGate

/-- Radius unit at layer i. The separating wall has radius 16 times this unit. -/
def s (p i : ℕ) : ℕ := 256^i*p

/-- The inner and outer laws both have free boundary conditions. -/
def Estimate (P : Observable → Prop) (C : ℝ) : Prop :=
  ∀ p n k : ℕ, 1 ≤ p → ∀ Ω : Finset Site, box (96*s p n) ⊆ Ω →
    ∀ F G : Fin k → Observable, (∀ i, P (F i)) → (∀ j, P (G j)) →
      (∀ i, DependsOn (F i) (box (2*p) : Set Site)) →
      (∀ j, DependsOn (G j) (box (96*s p n) : Set Site)ᶜ) →
      |(Matrix.of fun i j =>
        ∫ σ, F i σ * G j σ ∂(volumeLaw betaChi Ω 0 (exterior 0)).toMeasure).det| ≤
        C^k * (∏ i, ∫ σ, |F i σ| ∂(volumeLaw betaChi (box (8*p)) 0 (exterior 0)).toMeasure) *
          (∏ j, ∫ σ, |G j σ| ∂(volumeLaw betaChi (Ω \ box (32*s p n)) 0 (exterior 0)).toMeasure) *
          (C^k / Real.sqrt k.factorial)^n

abbrev FiniteEstimate := Estimate IsBoundedObservable

abbrev ContinuousEstimate := Estimate (fun F => Continuous F)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Wall
end
