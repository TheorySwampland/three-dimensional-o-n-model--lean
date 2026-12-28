module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Dual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Mirror

/-!
# Transfer from a single lattice mirror to the complete free shell

The fixed mirror is orthogonal to the third coordinate. All powers are
taken in lattice units. A common upper bound for the terms on the
intermediate interval replaces the maximum in the transfer inequality.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.Lattice.MaximalCorrelation (axisReflection translate)
open scoped Topology

/-- Reflection in the plane of third coordinate `h`. -/
def mirror (ν : ProbabilityMeasure (SpinConfiguration 2)) (X : Observable) (h : ℕ) : ℝ :=
  Real.sqrt (∫ σ, X σ * X (σ ∘ axisReflection 2 (2 * h)) ∂ν.toMeasure)

theorem mirror_nonneg (ν : ProbabilityMeasure (SpinConfiguration 2)) (X : Observable) (h : ℕ) :
    0 ≤ mirror ν X h := Real.sqrt_nonneg _

theorem mirror_smul (ν : ProbabilityMeasure (SpinConfiguration 2)) (X : Observable)
    (s : ℝ) (h : ℕ) : mirror ν (s • X) h = |s| * mirror ν X h := by
  simp only [mirror, Pi.smul_apply, smul_eq_mul, mul_mul_mul_comm s _ s, ← sq,
    integral_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

/-- Detection on a single family of mirrors at fixed physical radii. -/
def Detects (ν : ProbabilityMeasure (SpinConfiguration 2)) : Prop :=
  ∀ (n r : ℕ → ℕ) (X : ℕ → Observable), Tendsto n atTop atTop →
    (∀ j, IsBoundedObservable (X j)) → (∀ j, DependsOn (X j) (box (r j) : Set Site)) →
    (∀ k : ℕ, ∀ᶠ j in atTop, k * r j ≤ n j) →
    (∀ u : ℝ, 0 < u → u < 1 → ∃ C : ℝ, ∀ᶠ j in atTop,
      prediction (X j) ⌊u * n j⌋₊ ≤ C) →
    (∀ u : ℝ, 0 < u → u < 1 →
      Tendsto (fun j => mirror ν (X j) ⌊u * n j⌋₊) atTop (𝓝 0)) →
    Tendsto (fun j => prediction (X j) (n j)) atTop (𝓝 0)

/-- The power transfer at all sufficiently large initial radii. -/
def Transfers (ν : ProbabilityMeasure (SpinConfiguration 2)) (p C : ℝ) : Prop :=
  ∀ᶠ r : ℕ in atTop, ∀ L : ℕ, 2 * r ≤ L →
    ∀ X, IsBoundedObservable X → DependsOn X (box r : Set Site) →
    ∀ A : ℝ, 0 ≤ A → (∀ h : ℕ, 2 * r ≤ h → h ≤ L → (h : ℝ) ^ p * mirror ν X h ≤ A) →
      (L : ℝ) ^ p * prediction X L ≤ C * ((r : ℝ) ^ p * prediction X r + A)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
