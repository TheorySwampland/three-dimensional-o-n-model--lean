module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Definition
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Gaussian reports for the affine lattice response

A table is rooted at a window whose center lies in the lattice cell
at the origin. Relative positions and translational velocities are in
units of the net spacing. Scores use the original infinite-volume law.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology

open QFTInfra.Foundation ProbabilityTheory

/-- A finite local report, before selecting ordered tuples. -/
structure Table (I : Type) where
  root : I
  pos : I → Point 2
  signal : I × Fin 2 → Observable
  velocity : I → Posterior.Axis → Fin 2 → Observable

variable {I : Type} [Fintype I]

/-- Noise coordinates are independent, including between the two colors. -/
def noise (I : Type) [Fintype I] : Measure (I × Fin 2 → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 1

instance noise_probability : IsProbabilityMeasure (noise I) := by
  unfold noise
  infer_instance

def report (T : Table I) (σ : SpinConfiguration 2) (ξ : I × Fin 2 → ℝ) : I × Fin 2 → ℝ :=
  fun u => T.signal u σ + ξ u

/-- The root occurs once at the first position. All pairs of centers
must lie within the cutoff, including the two non-root centers. -/
def Included (T : Table I) (M : ℝ) (n : ℕ) (i : Fin n → I) : Prop :=
  (∃ h : 0 < n, i ⟨0, h⟩ = T.root) ∧ Function.Injective i ∧
    ∀ j k, Critical.Interaction.radius (T.pos (i j) - T.pos (i k)) ≤ M

open scoped Classical in
def chain (ν : Law) (M : ℝ) (c : Part) (T : Table I) (y : I × Fin 2 → ℝ) (n : ℕ) : ℝ :=
  (n.factorial : ℝ)⁻¹ * ∑ i : Fin n → I,
    if Included T M n i then
      ∑ b : Fin n → Posterior.Axis, Chain.weight n (polarization c) (T.pos ∘ i) b *
        Posterior.mixed ν T.signal T.velocity y n i b
    else 0

/-- Affine velocity needs exactly the pair and triangle terms. -/
def strain (ν : Law) (M : ℝ) (c : Part) (T : Table I) (y : I × Fin 2 → ℝ) : ℝ :=
  chain ν M c T y 2 + chain ν M c T y 3

def root (ν : Law) (M : ℝ) (c : Part) (T : Table I) : Observable :=
  fun σ => ∫ ξ, strain ν M c T (report T σ ξ) ∂noise I

def centered (ν : Law) (X : Observable) : Observable :=
  fun σ => X σ - ∫ τ, X τ ∂ν.toMeasure

/-- Palm average in lattice units. The deterministic intensity is
restored once, outside the integral over plans. -/
def raw (ν : Law) (ℓ M K : ℝ) {Ω : Type} [MeasurableSpace Ω] (μ : ProbabilityMeasure Ω)
    (D : Ω → Table I) (c : Part) : Observable :=
  fun σ => K * ℓ⁻¹ ^ 3 * ∫ ω, centered ν (root ν M c (D ω)) σ ∂μ.toMeasure

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid
end
