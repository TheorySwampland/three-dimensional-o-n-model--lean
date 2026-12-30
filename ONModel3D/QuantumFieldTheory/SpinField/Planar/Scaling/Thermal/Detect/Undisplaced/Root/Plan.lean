module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Small
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Plan
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Transfer.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Wall

/-! Bounds for random plans of local updates, and the smallness of a wall reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Root

section

variable {β : ℝ}

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

open NonGaussian

namespace Nets
open Stress.Fixed.Construction.Mesh.Root.Nets

variable (N : Nets) (W : Grid.Window)

variable (β) in
def WallSmall (ν : Grid.Law) (r : ℕ) (a D q M : ℝ) : Prop :=
  ∀ (p : Part) (b : Bool),
    (∫ ω, wallReading β ν (total r (N.changes W ν p b ω)) r ∂(N.palmLaw b).toMeasure) ≤
      D * M ^ q * Real.exp (-(a * M))

variable {N W} {ν : Grid.Law} {r : ℕ} {b : Bool} {a a' D D' q q' L M : ℝ}

theorem WallSmall.mono (h : (Nets.WallSmall β N) W ν r a D q M) (hM : 1 ≤ M) (hD : 0 ≤ D)
    (ha : a' ≤ a) (hd : D ≤ D') (hq : q ≤ q') : (Nets.WallSmall β N) W ν r a' D' q' M :=
  fun p b => (h p b).trans (remainder_mono hM hD ha hd hq)

end Nets

end

section

variable {β : ℝ}

open MeasureTheory

open Displacement

variable {Ξ : Type*} [MeasurableSpace Ξ] {π : Measure Ξ} [IsProbabilityMeasure π]
    {ν : Grid.Law} {r : ℕ} {H ρ : ℝ} {X : Ξ → Site → Observable}

variable (β) in
/-- Hypotheses at the origin of the marked plan, before multiplying by
the intensity. A single measure-preserving map reflects all the labels. -/
structure PlanBound (π : Measure Ξ) (ν : Grid.Law) (r : ℕ) (X : Ξ → Site → Observable)
    (H : ℝ) : Prop where
  nonneg : 0 ≤ H
  measurable : ∀ u ∈ box r, Measurable (fun p : Ξ × SpinConfiguration 2 => X p.1 u p.2)
  finite : ∀ u ∈ box r, ∀ σ, Integrable (fun ξ => X ξ u σ) π
  state : ∀ u ∈ box r, MemLp (fun p : Ξ × SpinConfiguration 2 => X p.1 u p.2) 2
    (π.prod ν.toMeasure)
  support : ∀ u ∈ box r, ∀ ξ, DependsOn (X ξ u) (box r : Set Site)
  centered : ∀ u ∈ box r, ∀ᵐ ξ ∂π, (∫ σ, X ξ u σ ∂ν.toMeasure) = 0
  reflect : ∃ θ : Ξ → Ξ, MeasurePreserving θ π π ∧ ∀ u ∈ box r, ∀ᵐ ξ ∂π, ∀ σ,
    X ξ (-u) (σ ∘ Neg.neg) = X (θ ξ) u σ
  free : Integrable (mass r X) (π.prod (freeCube β r).toMeasure)
  mass_le : (∫ p, mass r X p ∂π.prod (freeCube β r).toMeasure) ≤ H
  sixth : MemLp (mass r X) 6 (π.prod (freeCube β (2*r)).toMeasure)
  sixth_le : lpNorm (mass r X) 6 (π.prod (freeCube β (2*r)).toMeasure) ≤ H

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root
end
