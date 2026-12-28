module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! # Tests of the two-point function after removal of the flux translations

The argument uses only individual real matrix coefficients.  The normal
quadratic form is evaluated on finite lists of positions in a half space.
The half turn about the normal reverses the tangential displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace

abbrev Space := EuclideanSpace ℝ (Fin 3)

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def turn (a : Space) : Space ≃ₗᵢ[ℝ] Space :=
  (Submodule.span ℝ {a}).reflection

def basis (i : Fin 3) : Space := EuclideanSpace.single i 1

def face : Space := (Real.sqrt 2)⁻¹ • (basis 0 + basis 1)

inductive Normal : Space → Prop
  | coord (i : Fin 3) : Normal (basis i)
  | diagonal : Normal face

/-- The bound at the origin and at infinity for a primary of excess degree `q`. -/
structure Growth (q : ℝ) (g : Space → ℝ) : Prop where
  nonneg : 0 ≤ q
  cont : ∀ x ≠ 0, ContinuousAt g x
  bound : ∃ C : ℝ, 0 < C ∧ ∀ x ≠ 0, |g x| ≤ C * (1 + ‖x‖ ^ (-2 * q))

/-- Reflection positivity for a single polarization, including different times. -/
def Gram (a : Space) (g : Space → ℝ) : Prop :=
  ∀ (n : ℕ) (x : Fin n → Space), (∀ i, 0 < ⟪a, x i⟫_ℝ) → ∀ w : Fin n → ℝ,
    0 ≤ ∑ i, ∑ j, w i * w j * g (x i + turn a (x j))

/-- The tangentially even coefficient `f(x; A, Cₐ A)` or a sum of such coefficients. -/
structure Slice (q : ℝ) (a : Space) (g : Space → ℝ) : Prop extends Growth q g where
  unit : ‖a‖ = 1
  even : ∀ x, g (turn a x) = g x
  positive : Gram a g

/-- Radial test. The width is allowed to shrink in the tangential plane. -/
def heat {E : Type*} [NormedAddCommGroup E] (r : ℝ) (x : E) : ℝ :=
  Real.exp (-r * ‖x‖ ^ 2)

/-- The moments of orders zero, one and two are used at different spin thresholds. -/
def moment (r : ℝ) (n : ℕ) (a : Space) (g : Space → ℝ) : ℝ :=
  ∫ x, heat r x * ⟪a, x⟫_ℝ ^ n * g x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier
end
