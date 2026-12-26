module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! Plans, contact potentials and separable displacement costs for the split between two planes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport

open MeasureTheory Set

section Plan

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- A joint measure with prescribed marginals. -/
structure IsPlan (μ : Measure X) (ν : Measure Y) (π : Measure (X × Y)) : Prop where
  fst : π.map Prod.fst = μ
  snd : π.map Prod.snd = ν

/-- Optimality compares costs only among plans with the same marginals. -/
structure IsOptimal (μ : Measure X) (ν : Measure Y) (C : X × Y → ℝ)
    (π : Measure (X × Y)) : Prop extends IsPlan μ ν π where
  minimal : ∀ ρ, IsPlan μ ν ρ → (∫ z, C z ∂π) ≤ ∫ z, C z ∂ρ

end Plan

section Contact

variable {E : Type*} [MetricSpace E] [MeasurableSpace E]

/-- The supporting inequality and almost sure contact, with globally Lipschitz potentials. -/
structure Dual (K : Set E) (C : E × E → ℝ) (π : Measure (E × E)) (φ ψ : E → ℝ) : Prop where
  left : ∃ L, LipschitzWith L φ
  right : ∃ L, LipschitzWith L ψ
  le : ∀ x ∈ K, ∀ y ∈ K, φ x + ψ y ≤ C (x, y)
  eq : ∀ᵐ z ∂π, φ z.1 + ψ z.2 = C z

end Contact

variable {ι : Type*}
local notation "E" => (ι → ℝ)

/-- A separable cost with positive curvature. -/
structure Smooth (c : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ 2 c
  pos : ∀ x, 0 < deriv (deriv c) x

/-- Displacement interpolation, starting at the first marginal. -/
def point (s : ℝ) (z : E × E) : E := (1 - s) • z.1 + s • z.2

/-- The velocity read by the cost. -/
def speed (c : ℝ → ℝ) (z : E × E) : E := fun i => deriv c (z.1 i - z.2 i)

/-- Diagonal coefficients of the Hessian of the cost. -/
def weight (c : ℝ → ℝ) (z : E × E) : E := fun i => deriv (deriv c) (z.1 i - z.2 i)

/-- The lattice inequality compares two different densities. -/
def Cross (K : Set E) (p q : E → ℝ) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, p x * q y ≤ p (x ⊔ y) * q (x ⊓ y)

variable [Fintype ι]

/-- Total cost, summed over the coordinates. -/
def cost (c : ℝ → ℝ) (z : E × E) : ℝ := ∑ i, c (z.1 i - z.2 i)

/-- A measure given by a continuous, strictly positive density on its domain. -/
structure HasDensity (K : Set E) (p : E → ℝ) (μ : Measure E) : Prop where
  continuousOn : ContinuousOn p K
  pos : ∀ x ∈ K, 0 < p x
  eq : μ = (volume.restrict K).withDensity (fun x => ENNReal.ofReal (p x))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport
