module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Precision.Risk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Control
public import ONModel3D.StatisticalMechanics.Translation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Wall
public import ONModel3D.StatisticalMechanics.LayerBridge.Exterior.Joint
public import Mathlib.Probability.Kernel.CondDistrib

/-! # Prediction from exact exterior spins and a noisy exterior table -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse.Far

open MeasureTheory Filter ProbabilityTheory
open Critical NonGaussian StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open StatisticalMechanics.FixedCenter.Five
open scoped Topology

local instance spinNonempty : Nonempty (Spin 2) := ⟨exterior 0 0⟩

variable {I : Type} [Fintype I]

def prior (μ : Grid.Law) (S : Finset Site) (e : Pattern 2 S) : Grid.Law :=
  ⟨condDistrib id (read S) μ.toMeasure e, inferInstance⟩

def gain (μ : Grid.Law) (S : Finset Site) (g : I → Observable) (X : Observable) : ℝ :=
  ∫ e, ∫ p, Posterior.Precision.mean (prior μ S e) g X p ^ 2
    ∂(prior μ S e).toMeasure.prod (Heat.noise I) ∂μ.toMeasure.map (read S)

def law (Λ : Finset Site) : Grid.Law :=
  volumeLaw betaChi Λ 0 (exterior 0)

def field (x : Site) (j : Fin 2) : Observable := fun σ => (σ x).val j

def Estimate (ν : Grid.Law) (C : ℝ) : Prop :=
  ∀ (Λ S : Finset Site) (x z : Site) (r : ℕ), 1 ≤ r → move x (box (5*r)) ⊆ Λ →
    ‖x-z‖ ≤ (r:ℝ)/32 → Disjoint S (move x (box (r-1))) →
    ∀ (I : Type) [Fintype I] (g : I → Observable), (∀ i, Continuous (g i)) →
      (∀ i, DependsOn (g i) (↑(move x (box (r-1))) : Set Site)ᶜ) →
      ∀ j : Fin 2,
        gain (law Λ) S g (field x j) ≤ C * (boxSum ν r / (r:ℝ)^3) ∧
        gain (law Λ) S g (field x j - field z j) ≤
          C * (boxSum ν r / (r:ℝ)^3) * (‖x-z‖ / r)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse.Far
end
