module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Definition.Twist
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs

/-!
# Noisy observations in a free cubic annulus

This is the matching hypothesis in stress/gate.md (3). Both shells consist
of all their spins. Each observation is a real linear function of spins
plus independent noise. The same noise law is used at every scale.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open NonGaussian Filter MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

/-- The free annulus between the inner and outer cuts. -/
def annulus (A s : ℕ) : Finset Site := box (4 * A * s) \ box (s / 2)

/-- All lattice sites in a shell of radii s and 2s. -/
def shell (s : ℕ) : Finset Site := box (2 * s) \ box s

/-- The finite free Gibbs probability, specified by all continuous tests. -/
def IsAnnulusLaw (A s : ℕ) (π : ProbabilityMeasure (Pattern 2 (annulus A s))) : Prop :=
  ∀ f : C(Pattern 2 (annulus A s), ℝ),
    (∫ σ, f σ ∂π.toMeasure) = finiteExpectation betaChi (annulus A s) 0 f

/-- Read a spin as a two-vector. The zero extension is never used on
either observed shell when A ≥ 128 and s ≥ 1. -/
def spinAt {A s : ℕ} (σ : Pattern 2 (annulus A s)) (x : Site) : SpinSpace 2 :=
  if hx : x ∈ annulus A s then (σ ⟨x, hx⟩).val else 0

/-- The observation table only uses spins in the region between radii
s and 2As. The second input is a vector of independent scalar noises. -/
def report (A s : ℕ) {m : ℕ} (a : Fin m → Site → SpinSpace 2)
    (ω : Pattern 2 (annulus A s) × (Fin m → ℝ)) : Fin m → ℝ :=
  fun i => ω.2 i + ∑ x ∈ box (2 * A * s) \ box s, ⟪a i x, spinAt ω.1 x⟫_ℝ

/-- Total variation in the supremum-over-events convention, averaged
over all reports. Mathlib's tvDist uses the full variation norm. -/
def matchingError (A s : ℕ) {m : ℕ} (π : ProbabilityMeasure (Pattern 2 (annulus A s)))
    (noise : ProbabilityMeasure ℝ) (a : Fin m → Site → SpinSpace 2) : ℝ :=
  let law := π.toMeasure.prod (Measure.pi fun _ : Fin m => noise.toMeasure)
  let U := fun ω : Pattern 2 (annulus A s) × (Fin m → ℝ) =>
    fun x : ↥(shell s) => spinAt ω.1 x.val
  let V := fun ω : Pattern 2 (annulus A s) × (Fin m → ℝ) =>
    fun x : ↥(shell (A * s)) => spinAt ω.1 x.val
  let Y := report A s a
  let pair := condDistrib (fun ω => (U ω, V ω)) Y law
  let left := condDistrib U Y law
  let right := condDistrib V Y law
  ∫ y, tvDist (pair y) ((left y).prod (right y)) / 2 ∂(law.map Y)

/-- One fixed annulus ratio and a sequence of finite tables. At a fixed
accuracy j the number of rows and coefficient bound are independent of s.
The radius limit is taken first. The coefficients may vary with s. -/
def Matched (ν : ProbabilityMeasure (SpinConfiguration 2)) : Prop :=
  ∃ (A : ℕ) (noise : ProbabilityMeasure ℝ) (m : ℕ → ℕ) (C : ℕ → ℝ)
    (a : ∀ j : ℕ, ℕ → Fin (m j) → Site → SpinSpace 2),
    128 ≤ A ∧ noise.toMeasure ≪ volume ∧
    (∀ j, 0 < C j ∧ ∀ s : ℕ, 1 ≤ s → ∀ i x,
      ‖a j s i x‖ ≤ C j / Real.sqrt ((s : ℝ) ^ 3 * boxSum ν s)) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ᶠ s : ℕ in atTop,
      ∃ π : ProbabilityMeasure (Pattern 2 (annulus A s)),
        IsAnnulusLaw A s π ∧ matchingError A s π noise (a j s) < ε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
