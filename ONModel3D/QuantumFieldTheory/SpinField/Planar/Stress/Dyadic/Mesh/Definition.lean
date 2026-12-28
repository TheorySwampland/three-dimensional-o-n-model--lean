module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Definition
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# The lattice mesh of the microscopic stress

The field at a fixed net spacing and cutoff is measured in lattice
units. Its cell intensity is restored only after the mesh is chosen.
Both the free cube and the infinite state enter the local estimates.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh

open Critical Filter MeasureTheory Real
open scoped Topology

/-- Second moments at the origin with the physical cell factor included. -/
def CellMoment (ν : ProbabilityMeasure (SpinConfiguration 2))
    (h : ℕ → ℝ) (Q : Response.Microscopic) : Prop :=
  ∃ C q : ℝ, 0 < C ∧ 0 ≤ q ∧ ∀ᶠ n : ℕ in atTop, ∀ i j : Fin 3,
    MemLp (fun σ => Q n σ i j) 2 ν.toMeasure ∧
      Real.sqrt (∫ σ, (Q n σ i j) ^ 2 ∂ν.toMeasure) ≤
        C * (h n)⁻¹ ^ 3 * (1 + Real.log (1 / h n)) ^ q

/-- Lattice tensor indexed by a real net spacing and a cutoff in net steps. -/
abbrev Network := ℝ → ℝ → SpinConfiguration 2 → Tensor

/-- Net spacing in lattice steps. -/
def length (h : ℕ → ℝ) (n : ℕ) : ℝ := n * h n

/-- Cutoff in net steps. -/
def depth (A t : ℝ) : ℝ := (1 + Real.log (1 / t)) ^ A

/-- The unscaled reading at the selected mesh. -/
def sample (U : Network) (h : ℕ → ℝ) (A : ℝ) (n : ℕ) : SpinConfiguration 2 → Tensor :=
  U (length h n) (depth A (h n))

/-- Physical tensor at inverse spacing `n`. -/
def physical (U : Network) (h : ℕ → ℝ) (A : ℝ) : Response.Microscopic :=
  fun n σ => (n : ℝ) ^ 3 • sample U h A n σ

/-- The two contractions before restoring the physical cell intensity. -/
def probe (U : Network) (h : ℕ → ℝ) (A : ℝ) (p : Part) (n : ℕ) : Observable :=
  fun σ => contraction (polarization p) (sample U h A n σ)

/-- Local estimates for one unscaled tensor at a fixed cutoff. -/
structure Local (ν : ProbabilityMeasure (SpinConfiguration 2))
    (F : SpinConfiguration 2 → Tensor) (r : ℕ) (B : ℝ) : Prop where
  cubic : CubicTensor F
  traceless : ∀ σ, (F σ).trace = 0
  measurable : ∀ i j, Measurable (fun σ => F σ i j)
  support : ∀ i j, DependsOn (fun σ => F σ i j) (box r : Set Site)
  invariant : ∀ O : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2, ∀ σ τ : SpinConfiguration 2,
    (∀ x, (τ x).val = O (σ x).val) → F τ = F σ
  free : ∀ k : ℕ, r ≤ k → ∀ i j,
    Integrable (fun σ => F σ i j) (freeCube k).toMeasure ∧
      (∫ σ, |F σ i j| ∂(freeCube k).toMeasure) ≤ B
  state : ∀ i j, MemLp (fun σ => F σ i j) 2 ν.toMeasure ∧
    Real.sqrt (∫ σ, (F σ i j) ^ 2 ∂ν.toMeasure) ≤ B

/-- The common support and moment constants may depend on the family
of nets and are independent of the mesh parameter `n`. -/
def LocalBound (ν : ProbabilityMeasure (SpinConfiguration 2))
    (U : Network) (h : ℕ → ℝ) (A C K q : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, Local ν (sample U h A n) (reportRadius h C A n)
    (K * (length h n)⁻¹ ^ 3 * depth A (h n) ^ q)

/-- The single-mirror estimate for changing the readout mesh. The two
readings are subtracted in lattice units before any cell scaling. -/
def MirrorBound (ν : ProbabilityMeasure (SpinConfiguration 2))
    (U : Network) (h : ℕ → ℝ) (A C ε γ c K q : ℝ) : Prop :=
  ∃ b : ℕ, 0 < b ∧ ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, n ≤ m → m ≤ 2 * n → ∀ p : Part,
    ∀ s : ℕ, b * reportRadius h C A m ≤ s → s ≤ m →
      Shell.mirror ν (probe U h A p m - probe U h A p n) s ≤
        K * (length h m)⁻¹ ^ 3 *
          (Real.exp (-(c * depth A (h m) ^ γ)) +
            depth A (h m) ^ q * (length h m * depth A (h m) / s) ^ (3 + ε))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh
end
