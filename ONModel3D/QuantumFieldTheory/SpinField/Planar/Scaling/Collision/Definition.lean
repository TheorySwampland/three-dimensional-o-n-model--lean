module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Definition.Complex
public import ONModel3D.QuantumFieldTheory.SpinField.Definition.Conformal

/-!
# Two-point units and same-sign collisions

The unit here fixes the complex covariance. The lattice kernel is compared
on the full product space, including pairs in a common cell. All shrinking
tests act on the continuum law after taking the lattice limit.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision

open Critical Critical.Interaction Filter MeasureTheory NonGaussian QFTInfra.Foundation
open scoped Topology

/-- The index of the half-open cubic cell containing x. -/
def cell (a : Spacing) (x : Point 2) : Site :=
  fun i => ⌊x i / a.val⌋

/-- The real coefficient of the complex two-point function.
The value on the diagonal is immaterial to the integral. -/
def powerKernel (Δ : ℝ) (x y : Point 2) : ℝ :=
  radius (x - y) ^ (-2 * Δ)

/-- The covariance of Z = Φ¹ + iΦ² has coefficient one and no contact term. -/
def UnitCovariance (μ : FieldLaw 2) (Δ : ℝ) : Prop :=
  ∀ f g : RealTest,
    let K := fun x : Point 2 × Point 2 => powerKernel Δ x.1 x.2 * f x.1 * g x.2
    Integrable K ∧
    (∫ ω, magnetic ω f * starRingEnd ℂ (magnetic ω g) ∂μ.toMeasure) = (↑(∫ x, K x) : ℂ)

/-- The same lattice unit as for convergence of the field law. -/
def LocalSquare (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (Δ : ℝ) : Prop :=
  ∀ K : Set (Point 2 × Point 2), IsCompact K →
    let err := fun (a : Spacing) (x : Point 2 × Point 2) =>
      (z a).val ^ 2 * twoPoint ν (cell a x.1 - cell a x.2) - powerKernel Δ x.1 x.2
    (∀ a, IntegrableOn (fun x => (err a x) ^ 2) K) ∧
    Tendsto (fun a => ∫ x in K, (err a x) ^ 2) atBot (𝓝 0)

/-- Nonnegative unit-mass tests with supports shrinking to one point. -/
def Concentrates (f : ℕ → RealTest) (x : Point 2) : Prop :=
  (∀ j, HasCompactSupport ⇑(f j) ∧ (∀ y, 0 ≤ f j y) ∧ (∫ y, f j y) = 1) ∧
  ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ y ∈ tsupport ⇑(f j), radius (y - x) < ε

/-- At two distinct centers let any k positive and k negative insertions
coalesce within their respective groups, at unrelated rates. -/
def VanishingCollisions (μ : FieldLaw 2) : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ x y : Point 2, x ≠ y →
    ∀ f g : Fin k → ℕ → RealTest, (∀ i, Concentrates (f i) x) →
      (∀ i, Concentrates (g i) y) →
      Tendsto (fun j => ∫ ω, (∏ i, magnetic ω (f i j)) *
        starRingEnd ℂ (∏ i, magnetic ω (g i j)) ∂μ.toMeasure) atTop (𝓝 0)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision
end
