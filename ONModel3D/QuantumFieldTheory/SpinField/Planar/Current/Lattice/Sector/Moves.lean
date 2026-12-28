module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Value

/-!
# Convergence along moving sites

The value of the functional on a word is the limit along all sequences of
sites whose positions converge to the points of the word.

-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open Stress.Fixed Stress.Fixed.Construction
open Stress (position)
open Stress.Fixed.Construction.Response (mesh)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Lattice.Bound (Base)
open scoped Topology

/-- The sites are only assumed to converge, in units of the resolution. -/
def Moves (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing) (a b : ℕ)
    (r h : ℕ → ℕ) : Prop :=
  ∀ {n : ℕ} (l : Fin n → Base) (y : Config 2 n), Function.Injective y → ∀ x : ℕ → Fin n → Site,
    Tendsto (fun j => position (mesh (r j)) ∘ x j) (hyperfilter ℕ) (𝓝 y) →
      Tendsto (ratio ν a b r h fun j => ∏ i, shift (x j i) (slot z (r j) (l i)))
        (hyperfilter ℕ) (𝓝 (functional ν z a b r h (Functional.word l y)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector
end
