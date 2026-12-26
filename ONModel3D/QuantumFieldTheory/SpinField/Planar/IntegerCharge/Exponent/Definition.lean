module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Definition

/-!
# The second harmonic and two pairs of colliding fields

The lattice exponent is uniform as the ratio of two integer radii diverges.
The continuum bounds use fixed test shapes and two independent widths.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent

open Critical Critical.Interaction NonGaussian Scaling MeasureTheory QFTInfra.Foundation
open scoped ComplexConjugate

/-- The two-point function of the second harmonic at any displacement.
Conjugation invariance of the free state makes the expectation real. -/
def secondCorrelation (ν : ProbabilityMeasure (SpinConfiguration 2)) (y : Site) : ℝ :=
  ∫ σ, (phase (σ 0) ^ 2 * conj (phase (σ y) ^ 2)).re ∂ν.toMeasure

/-- The charge-two amplitude in units of the magnetic box sum divided by R³. -/
def relativeAmplitude (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ) : ℝ :=
  Growth.secondAmplitude ν R / (boxSum ν R / (R : ℝ) ^ 3)

/-- The error in the exponent tends to zero uniformly in the smaller radius.
The cutoff L controls the ratio R/r, even when r stays bounded. -/
def RatioExponent (ν : ProbabilityMeasure (SpinConfiguration 2)) (α : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ L : ℕ, 2 ≤ L ∧ ∀ r R : ℕ, 1 ≤ r → L * r ≤ R →
    let t := (r : ℝ) / R
    let q := relativeAmplitude ν R / relativeAmplitude ν r
    t ^ (α + ε) ≤ q ∧ q ≤ t ^ (α - ε)

/-- The charge-two correlation exponent in the lattice maximum norm,
uniform over every direction of the displacement. -/
def TwoPointExponent (ν : ProbabilityMeasure (SpinConfiguration 2)) (D : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, 1 < L ∧ ∀ y : Site, L ≤ ‖y‖ →
    ‖y‖ ^ (-2 * D - ε) ≤ secondCorrelation ν y ∧
    secondCorrelation ν y ≤ ‖y‖ ^ (-2 * D + ε)

/-- A smooth compactly supported probability density. -/
def IsProbabilityTest (f : RealTest) : Prop :=
  HasCompactSupport ⇑f ∧ (∀ x, 0 ≤ f x) ∧ (∫ x, f x) = 1

/-- Translate and shrink two independently chosen shapes to the same
center x at width u. Each density becomes u⁻³ f((· − x)/u). -/
def localize (f : Fin 2 → RealTest) (x : Point 2) (u : Spacing) : Fin 2 → RealTest :=
  let D : Point 2 ≃L[ℝ] Point 2 := ContinuousLinearEquiv.smulLeft (Units.mk0 u.val u.property.ne')
  fun i => (u.val ^ 3)⁻¹ • SchwartzMap.compSubConstCLM ℝ x
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ D.symm (f i))

/-- A balanced fourth moment. The two tests of each sign may differ. -/
def fourPoint (μ : FieldLaw 2) (f g : Fin 2 → RealTest) : ℂ :=
  ∫ ω, (magnetic ω (g 0) * magnetic ω (g 1)) *
    conj (magnetic ω (f 0) * magnetic ω (f 1)) ∂μ.toMeasure

/-- The two-point coefficient for the leading zero, with g carrying
positive charge and f carrying negative charge. -/
def pairing (μ : FieldLaw 2) (f g : RealTest) : ℂ :=
  ∫ ω, magnetic ω g * conj (magnetic ω f) ∂μ.toMeasure

/-- At unit separation the two widths go to zero independently. The
first-zero deficit uses one test of each sign. The fourth moment uses
four arbitrary shapes, including the case of two identical pairs. -/
def FusionBounds (μ : FieldLaw 2) (α : ℝ) : Prop :=
  ∀ x y : Point 2, radius (x - y) = 1 → ∀ f g : Fin 2 → RealTest,
    (∀ i, IsProbabilityTest (f i)) → (∀ i, IsProbabilityTest (g i)) →
    ∃ c C δ : ℝ, 0 < c ∧ 0 < C ∧ 0 < δ ∧
      ∀ u v : Spacing, u.val ≤ δ → v.val ≤ δ →
        let a := localize f x u
        let b := localize g y v
        let M := fourPoint μ a b
        let G := pairing μ (a 0) (b 0)
        let loss := 1 - FirstZero.first μ ![b 0, a 0] / G.re
        let scale := (u.val * v.val) ^ α
        M.im = 0 ∧ c * scale ≤ M.re ∧ M.re ≤ C * scale ∧
        G.im = 0 ∧ 0 < G.re ∧ c * scale ≤ loss ∧ loss ≤ C * scale

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent
end
