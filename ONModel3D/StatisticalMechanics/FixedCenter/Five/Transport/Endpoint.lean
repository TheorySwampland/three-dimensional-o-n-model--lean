module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Injective
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Matrix.MeasurableSpace

/-! Coordinatewise versions of the two endpoint maps. On exceptional fibres we take
each coordinate maximum separately, so the monotonicity needed for integration on
coordinate lines holds everywhere. On regular fibres there is a unique contact. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport

open MeasureTheory Set

variable {ι : Type*} [Fintype ι]
local notation "E" => (ι → ℝ)
local notation "P" => ((ι → ℝ) × (ι → ℝ))

/-- The largest value of an observable on a compact fibre, extended by zero. -/
def fibreMax (S : Set P) (f : P → E) (g : P → ℝ) (x : E) : ℝ :=
  sSup (g '' (S ∩ f ⁻¹' {x}))

/-- A version of the optimal map on the whole box. -/
def target (π : Measure P) (x : E) : E :=
  fun i => fibreMax π.support Prod.fst (fun z => z.2 i) x

/-- A version of the inverse optimal map on the whole box. -/
def source (π : Measure P) (y : E) : E :=
  fun i => fibreMax π.support Prod.snd (fun z => z.1 i) y

/-- The regularity needed on each line parallel to a coordinate axis. -/
structure Endpoint (K : Set E) (T : E → E) : Prop where
  measurable : Measurable T
  mapsTo : MapsTo T K K
  mono : ∀ x ∈ K, ∀ y ∈ K, ∀ i, (∀ j, j ≠ i → x j = y j) → x i ≤ y i → T x i ≤ T y i

variable [DecidableEq ι]

/-- The derivative matrix with respect to the coordinate basis. -/
def jac (T : E → E) (x : E) : Matrix ι ι ℝ :=
  Matrix.of fun i j => fderiv ℝ T x (Pi.single j 1) i

omit [Fintype ι] in
@[simp]
theorem jac_apply (T : E → E) (x : E) (i j : ι) :
    jac T x i j = fderiv ℝ T x (Pi.single j 1) i := rfl

theorem measurable_jac (T : E → E) : Measurable (jac T) :=
  Matrix.measurable_iff.mpr fun i j =>
    (measurable_pi_apply i).comp (measurable_fderiv_apply_const ℝ T (Pi.single j 1))

/-- Ordinary derivatives on both sides of almost every pair, related by inversion.
The cost-weighted derivative of the forward map is symmetric positive definite. -/
structure Regular (K : Set E) (c : ℝ → ℝ) (π : Measure P) : Prop where
  target : Endpoint K (Transport.target π)
  source : Endpoint K (Transport.source π)
  ae : ∀ᵐ z ∂π, Transport.target π z.1 = z.2 ∧ Transport.source π z.2 = z.1 ∧
    DifferentiableAt ℝ (Transport.target π) z.1 ∧ DifferentiableAt ℝ (Transport.source π) z.2 ∧
    jac (Transport.source π) z.2 = (jac (Transport.target π) z.1)⁻¹ ∧
    (Matrix.diagonal (weight c z) * jac (Transport.target π) z.1).PosDef

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport
