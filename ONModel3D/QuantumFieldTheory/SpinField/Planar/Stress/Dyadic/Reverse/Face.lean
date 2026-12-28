module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Reverse.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Door.Factor
public import ONModel3D.StatisticalMechanics.Stiffness.Frozen.Surface

/-!
# The six groups of bonds in the partially opened cube

Bonds are oriented in the positive coordinate directions. On the
negative face their source is one lattice step outside. Face pair
`i` is shortened along the earlier axes only.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse

open Critical NonGaussian Filter MeasureTheory Real
open scoped Topology
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stiffness.Frozen (crossing)
open WallGate.Door

/-- The cube wall at free-box index `k`, with a strip of width `m`
omitted next to each earlier face. -/
def face (k m : ℕ) (i : Fin 3) (pos : Bool) : Finset LatticeBond :=
  (crossing (box (4 * k))).filter fun e =>
    e.2 = i ∧ e.1 i = (if pos then 4 * (k : ℤ) else -(4 * (k : ℤ)) - 1) ∧
      ∀ j : Fin 3, j < i → |e.1 j| + (m : ℤ) ≤ 4 * k

def faces (k m : ℕ) : Finset LatticeBond :=
  Finset.univ.biUnion fun p : Fin 3 × Bool => face k m p.1 p.2

theorem mem_face {k m : ℕ} {i : Fin 3} {pos : Bool} {e : LatticeBond} :
    e ∈ face k m i pos ↔ e ∈ crossing (box (4 * k)) ∧ e.2 = i ∧
      e.1 i = (if pos then 4 * (k : ℤ) else -(4 * (k : ℤ)) - 1) ∧
      ∀ j : Fin 3, j < i → |e.1 j| + (m : ℤ) ≤ 4 * k := Finset.mem_filter

theorem faces_subset (k m : ℕ) : faces k m ⊆ crossing (box (4 * k)) := by
  intro e he
  obtain ⟨_, _, hi⟩ := Finset.mem_biUnion.mp he
  exact (mem_face.mp hi).1

/-- Average in the full state after deleting precisely the main face groups. -/
def partialMean (ν : ProbabilityMeasure (SpinConfiguration 2)) (k m : ℕ) (f : Observable) :=
  ∫ σ, f σ * factor ν (faces k m) σ ∂ν.toMeasure

/-- The event-sensitive estimate obtained by interpolating the six faces. -/
def FaceBound (ν : ProbabilityMeasure (SpinConfiguration 2)) (c C : ℝ) (J : ℕ) : Prop :=
  ∀ᶠ r : ℕ in atTop, ∀ f, Test r f → ∀ H : ℝ, 0 ≤ H →
    (∫ σ, f σ ∂ν.toMeasure) ≤ exp (-H) →
    ∀ k : ℕ, r ≤ 2 * k → k ≤ r → ∀ m : ℕ, J ≤ m → J * m ≤ r →
      partialMean ν k m f ≤ faceCost c C r m H

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse
end
