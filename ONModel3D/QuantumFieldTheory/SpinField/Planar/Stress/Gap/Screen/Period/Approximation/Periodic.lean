module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Period.Approximation.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Period.Grid.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Period.Local.Chart

/-! # Separated longitudinal blocks in a periodic chart -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology
open StatisticalMechanics Construction

open StatisticalMechanics.LayerBridge

/-- Periodic comparison at a fixed upper bound for the aspect ratio. -/
def PeriodicSmall (ν : ProbabilityMeasure (SpinConfiguration 2)) : Prop :=
  ∀ (k n : ℕ) (C ε : ℝ), 0 < C → 0 < ε → ∃ N : ℕ, ∃ A₀ : ℝ,
    ∀ R : ℕ, N ≤ R → ∀ (L : ℕ) [NeZero L], 16*R ≤ L → L ≤ n*R →
    ∀ A : ℝ, A₀ ≤ A → Flow.Record ν R A →
    ∀ s : ℕ, R ≤ k*s → 32*s ≤ R → ∀ u v : Site, u ∈ box (3*R) → v ∈ box (3*R) →
    128*(s:ℤ) ≤ v 0 - u 0 → ∀ a b : Site → ℝ, Smooth R C a → Smooth R C b →
    (∀ x, x-u ∉ box s → a x = 0) → (∀ x, x-v ∉ box s → b x = 0) →
    |Twist.average (weight L (Grid.u L) (Grid.v L) betaChi)
      (Local.read (Grid.site L) (fun σ => Block R a σ * Block R b σ))| ≤ ε*A^2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period
end
