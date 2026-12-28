module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Reverse

/-!
# Box estimates for the reverse comparison

The test is fixed throughout the iteration. At each step the free
box shrinks by four times the chosen gap in lattice units. Even the
smallest box still has radius at least twice the test radius.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse

open Critical NonGaussian Filter MeasureTheory Real
open scoped Topology

/-- A Borel reading of one fixed inner cube. -/
structure Test (r : ℕ) (f : Observable) : Prop where
  measurable : Measurable f
  support : DependsOn f (box r : Set Site)
  range : ∀ σ, f σ ∈ Set.Icc 0 1

/-- The reading in the free box of radius `4 * k`. -/
def average (k : ℕ) (f : Observable) := ∫ σ, f σ ∂(freeCube k).toMeasure

theorem Test.average_nonneg {r : ℕ} {f : Observable} (h : Test r f) (k : ℕ) :
    0 ≤ average k f := integral_nonneg fun σ => (h.range σ).1

theorem Test.average_le_one {r : ℕ} {f : Observable} (h : Test r f) (k : ℕ) :
    average k f ≤ 1 := by
  refine (integral_mono_of_nonneg (ae_of_all _ fun σ => (h.range σ).1)
    (integrable_const 1) (ae_of_all _ fun σ => (h.range σ).2)).trans_eq ?_
  simp

/-- Cost after the six main face groups have been removed. -/
def faceCost (c C : ℝ) (r m : ℕ) (H : ℝ) :=
  C * exp (C * ((r : ℝ) / m) ^ 2 - c * ((m : ℝ) / r) ^ 2 * min (r : ℝ) H)

/-- Cost of finishing the edge strips, relative to a smaller free box. -/
def edgeCost (β C : ℝ) (r g m : ℕ) :=
  C * ((r : ℝ) / g) * ((m : ℝ) / g) ^ β

/-- One step of the nested comparison. The small parameter `m` is the
strip width, `g` the available gap, and `β` the gain above first order. -/
def Step (ν : ProbabilityMeasure (SpinConfiguration 2)) (β c C : ℝ) (J : ℕ) : Prop :=
  ∀ᶠ r : ℕ in atTop, ∀ f, Test r f → ∀ H : ℝ, 0 ≤ H →
    (∫ σ, f σ ∂ν.toMeasure) ≤ exp (-H) →
    ∀ k : ℕ, r ≤ 2 * k → k ≤ r →
    ∀ g m : ℕ, 8 * g ≤ r → J ≤ m → J * m ≤ g →
      average k f ≤ faceCost c C r m H + edgeCost β C r g m * average (k - g) f

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse
end
