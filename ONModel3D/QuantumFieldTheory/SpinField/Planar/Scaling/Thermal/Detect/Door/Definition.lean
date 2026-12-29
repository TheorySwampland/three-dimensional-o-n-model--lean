module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Door.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Definition.Template
public import ONModel3D.StatisticalMechanics.PhaseDiagram.BondReading

/-! Normalized deletion of bonds at an arbitrary coupling, with separated
local insertions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Door

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.WallGate
open Stress.Fixed.Construction.WallGate.Door
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open MeasureTheory NonGaussian Filter
open scoped Topology

variable {β : ℝ}

/-- The unnormalized factor that removes exactly the bonds of D. -/
def tilt (β : ℝ) (D : Finset LatticeBond) : Observable :=
  bondTilt 2 D (fun _ => β)

/-- The density relative to the original measure. -/
def factor (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)) (D : Finset LatticeBond)
    (σ : SpinConfiguration 2) : ℝ :=
  tilt β D σ / ∫ τ, tilt β D τ ∂ν.toMeasure

/-- Joint bound at a fixed overall scale. Each local insertion only costs
its first absolute prediction on the smaller free cube. -/
def Mixed (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)) (K L : Type)
    [Fintype K] [Fintype L] (c C : ℝ) (n : ℕ) : Prop :=
  ∀ s : ℕ, 1 ≤ s → 32 * (s : ℝ) ≤ c * n →
    ∀ (D : K → Finset LatticeBond) (A : K → Finset Site) (x : L → Site)
      (Z : L → Observable) (g : K → Observable),
      (∀ k, ∀ e ∈ D k, e.1 ∈ A k ∧ target e ∈ A k) →
      (∀ k, A k ⊆ box (100 * n)) →
      (∀ l, x l ∈ box (100 * n)) →
      (Pairwise fun i j => ∀ u ∈ A i, ∀ v ∈ A j, c * n ≤ ‖u - v‖) →
      (Pairwise fun i j => c * n ≤ ‖x i - x j‖) →
      (∀ k l, ∀ u ∈ A k, c * n ≤ ‖u - x l‖) →
      (∀ l, Continuous (Z l)) → (∀ l, DependsOn (Z l) (box s : Set Site)) →
      (∀ k, Continuous (g k)) → (∀ k, DependsOn (g k) (A k : Set Site)) →
      (∀ k σ, |g k σ| ≤ 1) →
      |∫ σ, (∏ l, Z l (QFTInfra.Lattice.MaximalCorrelation.translate (x l) σ)) *
        (∏ k, factor β ν (D k) σ * g k σ) ∂ν.toMeasure| ≤
        C * ∏ l, prediction β (Z l) s

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Door
end
