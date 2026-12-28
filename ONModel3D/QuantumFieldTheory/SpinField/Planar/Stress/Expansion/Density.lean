module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Regular.Mesh
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Magnetic

/-! # Discrete density of a single stress split at fixed physical width -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid

open Critical MeasureTheory QFTInfra.Foundation

variable {n : ℕ}

/-- The stress center is replaced by two sites. Spectator sites are unchanged. -/
def splitSites (R : ℕ+) (j : Fin 3) (s : Bool) (x : Fin (n+1) → Site) : Fin (n+2) → Site :=
  let v := offset R.val j s
  Fin.cons (x 0 + v) (Fin.cons (x 0 - v) (Fin.tail x))

/-- One magnetic word in the split sum. The two legs have the same color. -/
def magneticPair (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (t : Spacing) (R : ℕ+) (l : Fin n → Fin 2) (j : Fin 3) (s : Bool) (i : Fin 2)
    (x : Fin (n+1) → Site) : ℝ :=
  (z (ratioMesh t R)).val ^ (n+2) *
    spinMoment ν (Fin.cons i (Fin.cons i l)) (splitSites R j s x)

/-- The six directions use the current mesh and physical half-distance √2 t. -/
def splitMagnetic (ν : ProbabilityMeasure (SpinConfiguration 2)) (Δ B : ℝ)
    (z : Spacing → Spacing) (t : Spacing) (R : ℕ+) (A : Tensor)
    (l : Fin n → Fin 2) (x : Fin (n+1) → Site) : ℝ :=
  (-(3 * Δ) / (8 * Real.pi * B)) * ((2 * (Real.sqrt 2 * t.val)) ^ (2 * Δ - 3) / 2) *
    ∑ j : Fin 3, ∑ s : Bool, weight A j s *
      ∑ i : Fin 2, magneticPair ν z t R l j s i x

/-- The same matrix units, cutoff and grid volumes as in the smeared lattice word. -/
def splitLattice (ν : ProbabilityMeasure (SpinConfiguration 2)) (Δ B : ℝ)
    (z : Spacing → Spacing) (t : Spacing) (R : ℕ+) (f : Fin n → SpinTest 2)
    (A : Point 2 → Tensor) (m : Config 2 (n+1) → ℝ) : ℝ :=
  ∑ l, ∑ b, gridSum (ratioMesh t R) (testWeight f A m l b)
    (splitMagnetic ν Δ B z t R (Insertion.pair b) l)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid
end
