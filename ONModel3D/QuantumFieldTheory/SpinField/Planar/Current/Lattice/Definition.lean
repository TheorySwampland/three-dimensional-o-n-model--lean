module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Definition.LatticeCorrelation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Definition.Continuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Definition.PointSplitting

/-! The one-bond realization and independent spin-pair measurement of the
XY current. The unit of the bond is fixed by the angular Ward identity.
See X573, T25, and the spin-one channel in X627. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice

open Critical.Interaction hiding radius
open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

/-- Current coefficient in real-component two-point units. -/
def currentCoefficient (B : ℝ) : ℝ := (16 * Real.pi ^ 2 * B)⁻¹

/-- Longitudinal measurement on parallel positive bonds n sites apart.
The reflection matrix of a vector has longitudinal eigenvalue −1. -/
def axialCoefficient (ν : ProbabilityMeasure (SpinConfiguration 2)) (i : Fin 3) (n : ℕ) : ℝ :=
  -(n : ℝ) ^ 4 * bondPair ν NonGaussian.betaChi i (Pi.single i (n : ℤ))

/-- The antisymmetric channel of the spin four-point function fixes the
current. All pair widths shrink independently, including for derivatives.
The sign of the axial two-current measurement is the longitudinal sign. -/
structure SpinPairMeasurement (ν : ProbabilityMeasure (SpinConfiguration 2))
    (K : Kernel 2) (Δ C B : ℝ) (G : Mixed) : Prop where
  positive : 0 < B
  spinOne : HasSpinOne (K 4) Δ B
  coefficient : C = currentCoefficient B
  splitting : ∀ m n (l : Fin n → Fin 2)
      (I : List (Fin (m + n) × Fin 3)) (A : Set (Config 2 (m + n))),
      IsCompact A → (∀ x ∈ A, Function.Injective x) →
      ∀ v : ℕ → Fin m → Point 2, (∀ k j, radius (v k j) = 1) →
      ∀ h : ℕ → Fin m → Spacing, (∀ j, Tendsto (fun k => h k j) atTop atBot) →
      TendstoUniformlyOn (fun k x =>
        partialDerivatives I (spinPairKernel K Δ B (v k) (h k) l) x -
        partialDerivatives I (polarizedKernel G (v k) l) x) (fun _ => 0) atTop A
  axial : ∀ i : Fin 3, Tendsto (axialCoefficient ν i) atTop (𝓝 C)

/-- One oriented lattice bond gives all separated products and every
single insertion on overlapping spin tests, along every vanishing mesh.
Only the spins use the arbitrary positive function z. -/
structure IsLatticeCurrent (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (z : Spacing → Spacing) (μ : FieldLaw 2) (K : Kernel 2) (Δ C : ℝ)
    (G : Mixed) (L : Insertion) : Prop where
  continuum : IsConformalCurrent μ K Δ C G L
  separated : HasLatticeCorrelations ν (observable z) G
  smeared : ∀ a : ℕ → Spacing, Vanishing a →
    IsInsertionLimit ν (fun h σ => (z h).val • S h σ) a L

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice
end
