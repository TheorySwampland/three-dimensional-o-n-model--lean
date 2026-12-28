module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Period.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Flow.Bond

/-! # Separated smooth longitudinal blocks on the infinite lattice -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology
open StatisticalMechanics Construction

structure Smooth (R : ℕ) (C : ℝ) (a : Site → ℝ) : Prop where
  support : ∀ x, x ∉ box (4*R) → a x = 0
  bound : ∀ x, |a x| ≤ C
  lip : ∀ x y, |a x - a y| * (R:ℝ) ≤ C * dist x y

def Block (R : ℕ) (a : Site → ℝ) (σ : SpinConfiguration 2) : ℝ :=
  (∑ x ∈ box (4*R), a x * (Current.bond betaChi 0 (x - Pi.single 0 1) σ +
    Current.bond betaChi 0 x σ)) / R

/-- Smallness at record scales, tested on two longitudinally separated cubes. -/
def Small (ν : ProbabilityMeasure (SpinConfiguration 2)) : Prop :=
  ∀ (k : ℕ) (C ε : ℝ), 0 < C → 0 < ε → ∃ N : ℕ, ∃ A₀ : ℝ,
    ∀ R : ℕ, N ≤ R → ∀ A : ℝ, A₀ ≤ A → Flow.Record ν R A →
    ∀ s : ℕ, R ≤ k*s → 32*s ≤ R → ∀ u v : Site, u ∈ box (3*R) → v ∈ box (3*R) →
    128*(s:ℤ) ≤ v 0 - u 0 → ∀ a b : Site → ℝ, Smooth R C a → Smooth R C b →
    (∀ x, x-u ∉ box s → a x = 0) → (∀ x, x-v ∉ box s → b x = 0) →
    |∫ σ, Block R a σ * Block R b σ ∂ν.toMeasure| ≤ ε*A^2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period
end
