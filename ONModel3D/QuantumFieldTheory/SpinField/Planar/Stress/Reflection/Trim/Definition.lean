module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Project

/-! # A single truncation step for all cubic parities -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open StatisticalMechanics NonGaussian MeasureTheory Filter
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology

def PreservesParity (X Y : Observable) : Prop :=
  ∀ (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) (δ : ℝ), δ = 1 ∨ δ = -1 →
    (∀ ω, X (ω ∘ signedPermutation π (direction ∘ s)) = δ * X ω) →
      ∀ ω, Y (ω ∘ signedPermutation π (direction ∘ s)) = δ * Y ω

def Truncation (σ : ℝ) : Prop :=
  ∃ b : ℕ, 16 ≤ b ∧ ∃ M : ℝ, 0 < M ∧ ∀ᶠ t : ℕ in atTop,
    ∀ X : Observable, IsBoundedObservable X → DependsOn X (box t : Set Site) →
      ∃ Y : Observable, IsBoundedObservable Y ∧ DependsOn Y (box (b * t) : Set Site) ∧
        (∀ ω, |Y ω| ≤ M * prediction X t) ∧
        prediction (X - Y) (b * t) ≤ (b : ℝ) ^ (-σ) * prediction X t ∧ PreservesParity X Y

namespace WallGate

/-- Delete the radius-`4t` cube, keeping free edges on the remaining sites. -/
def outside (t R : ℕ) : ProbabilityMeasure (SpinConfiguration 2) :=
  volumeLaw betaChi (box (4 * R) \ box (4 * t)) 0 (exterior 0)

/-- One-sided effect of the hole on tests of the distant wall. -/
def HoleBound (t R : ℕ) (ε : ℝ) : Prop :=
  ∀ H : Observable, Measurable H → DependsOn H (cubeWall R : Set Site) →
    (∀ ω, 0 ≤ H ω) → (∀ ω, H ω ≤ 1) →
      (∫ ω, H ω ∂(outside t R).toMeasure) ≤ (∫ ω, H ω ∂(freeCube R).toMeasure) + ε

def SmallHole : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ᶠ b : ℕ in atTop, ∀ᶠ t : ℕ in atTop, HoleBound t (b * t) (D / b)

end WallGate

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
