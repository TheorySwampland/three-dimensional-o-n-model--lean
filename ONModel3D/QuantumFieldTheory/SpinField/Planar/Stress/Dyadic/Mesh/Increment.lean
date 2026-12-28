module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Definition

/-!
# Rooted increments on two adjacent meshes

The undifferentiated prediction includes both the cutoff error and
the change with all roots moved to the marked cell. The first spatial
moment and the individual displacements are only used on a mirror.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh

open Critical Filter MeasureTheory Real
open scoped Topology
open Displacement

/-- One common-cutoff increment and the two local costs before translation. -/
structure Rerooted (ν : ProbabilityMeasure (SpinConfiguration 2)) (r : ℕ)
    (X E : Observable) (W : Site → Observable) (B : ℝ) : Prop where
  eq : X = E + Root.shiftSum r W
  error : InBox ν r E
  readings : ∀ u ∈ box r, InBox ν r (W u)
  cost : prediction E r + prediction (Root.total r W) r ≤ B

/-- The first moment is inversion odd. The individual summands are
centered and even under internal spin reversal. These are the two
corresponding decay bounds, at every sufficiently distant mirror. -/
def MomentDecay (ν : ProbabilityMeasure (SpinConfiguration 2)) (r : ℕ)
    (W : Site → Observable) (k : ℕ) (ε H : ℝ) : Prop :=
  ∀ s : ℕ, k * r ≤ s →
    (∑ i : Fin 3, Shell.mirror ν (Root.first r W i) s) ≤
      H * r * ((r : ℝ) / s) ^ (2 + ε) ∧
    (∑ u ∈ box r, Shell.mirror ν (W u) s) ≤
      H * ((r : ℝ) / s) ^ (1 + ε)

/-- The common-scale change, with the lattice intensity still included. -/
def IncrementBound (ν : ProbabilityMeasure (SpinConfiguration 2))
    (U : Network) (h : ℕ → ℝ) (A C ε γ c H q : ℝ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, n ≤ m → m ≤ 2 * n → ∀ p : Part,
    let r := 2 * reportRadius h C A m
    let M := depth A (h m)
    let Z := probe U h A p m - probe U h A p n
    ∃ (E : Observable) (W : Site → Observable),
      Rerooted ν r Z E W (H * (length h m)⁻¹ ^ 3 * exp (-(c * M ^ γ))) ∧
      MomentDecay ν r W k ε (H * (length h m)⁻¹ ^ 3 * M ^ q)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh
end
