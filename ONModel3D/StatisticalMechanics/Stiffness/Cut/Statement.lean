module

public import ONModel3D.StatisticalMechanics.Stiffness.Color.Statement
public import ONModel3D.StatisticalMechanics.Stiffness.Markov.Side
public import ONModel3D.StatisticalMechanics.Stiffness.Joint.Field

/-! The rough cut of a macroscopic box and its derivative budget,
continuity/scalar-variance/equality.md, (3) to (5), and
continuity/plane-stiffness.md, (6) to (8), for any number of components.

The box is `[0,M] × [-M,M]²` with `M = ⌈R^3.003⌉`. Its six faces are moved
inwards by less than `ε R` along one random surface with bumps at all dyadic
scales. The spins on the remaining sites predict a reading `F` of the other
side of the plane `x 0 = 0`, and the predictions are averaged over the surface. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut

open Filter MeasureTheory
open Mark (Axes)
open Color (cover shade quench amplitude covariance HasGradient IsAligned Disintegrates)
open Markov (given level mirror reindex)
open Directional (adjacent)
open PhaseDiagram (LatticeBond)
open scoped InnerProductSpace Topology ENNReal

variable {N : ℕ+}

section Window

/-- A finite combination of bounded readings of single bonds in `S`, with total
weight at most `c`. A reading of one site is a reading of a bond. -/
def IsProbe (S : Set Site) (c : ℝ) (F : SpinConfiguration N → ℝ) : Prop :=
  ∃ (I : Finset LatticeBond) (b : LatticeBond → ℝ) (f : LatticeBond → SpinConfiguration N → ℝ),
    (∀ e ∈ I, Continuous (f e) ∧ DependsOn (f e) {e.1, target e} ∧ (∀ σ, |f e σ| ≤ 1) ∧
      e.1 ∈ S ∧ target e ∈ S) ∧
    (∀ σ, F σ = ∑ e ∈ I, b e * f e σ) ∧ ∑ e ∈ I, |b e| ≤ c

/-- Readings at the scales `R` of a fixed macroscopic region strictly to the
left of the plane `x 0 = 0`. The last condition is the continuity of the
reading under macroscopic translations across the plane. -/
structure IsWindow (ν : ProbabilityMeasure (SpinConfiguration N))
    (F : ℕ → SpinConfiguration N → ℝ) : Prop where
  probe : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ᶠ R : ℕ in atTop,
    IsProbe {x | (x 0 : ℝ) ≤ -(c * R) ∧ ∀ i, |(x i : ℝ)| ≤ C * R} (C * (R:ℝ) ^ (3/2 : ℝ)) (F R)
  energy : ∃ C : ℝ, ∀ᶠ R : ℕ in atTop, ∫ σ, F R σ ^ 2 ∂ν.toMeasure ≤ C
  modulus : ∃ C : ℝ, ∀ᶠ R : ℕ in atTop, ∀ n : ℕ, n ≤ R →
    ∫ σ, (F R (reindex (mirror 0 0) σ) - F R (reindex (mirror 0 n) σ)) ^ 2 ∂ν.toMeasure ≤
      C * ((n + 1) / R) ^ 2

/-- A natural number as a positive length. -/
def natScale (R : ℕ) : QuantumFieldTheory.SpinField.OrderedPhase.Scale :=
  ⟨max (R:ℝ) 1, lt_max_of_lt_right one_pos⟩

end Window

section Shape

/-- The length `M = ⌈R^3.003⌉` of the box. -/
def extent (R : ℕ) : ℕ := ⌈(R:ℝ) ^ (3.003 : ℝ)⌉₊

/-- The largest displacement `⌈ε R⌉` of the faces. -/
def inset (ε : ℝ) (R : ℕ) : ℕ := ⌈ε * R⌉₊

/-- The distance to the six faces of `[0,M] × [-M,M]²`, positive inside. -/
def rim (M : ℕ) (x : Site) : ℤ := min (min (x 0) (M - x 0)) (min (M - |x 1|) (M - |x 2|))

/-- The sites between the faces and the largest displacement. This set is
contained in the union of the six coordinate slabs of width `n`. -/
def band (M n : ℕ) : Set Site := {x | 0 ≤ rim M x ∧ rim M x ≤ n}

/-- The weights of a random finite set whose frontier lies in the middle part
of the band. -/
structure IsMixture (M n : ℕ) (w : Finset Site → ℝ) : Prop where
  nonneg : ∀ S, 0 ≤ w S
  total : ∑ S ∈ (box M).powerset, w S = 1
  inside : ∀ S, w S ≠ 0 → ∀ x ∈ S, (n:ℤ) ≤ 4 * rim M x
  filled : ∀ S, w S ≠ 0 → ∀ x, 3 * (n:ℤ) ≤ 4 * rim M x → x ∈ S

end Shape

section Predict

/-- The bonds between `S` and its complement, read in two configurations. -/
def link (S : Finset Site) (σ τ : SpinConfiguration N) : ℝ :=
  ∑ x ∈ S, ∑ y ∈ adjacent x \ S, ⟪(σ x).val, (τ y).val⟫_ℝ

/-- The bonds inside `S`. -/
def bulk (S : Finset Site) (σ : SpinConfiguration N) : ℝ :=
  (∑ x ∈ S, ∑ y ∈ adjacent x with y ∈ S, ⟪(σ x).val, (σ y).val⟫_ℝ) / 2

/-- The partition function of `S` with the exterior spins of `τ`. -/
def normalizer (β : ℝ) (S : Finset Site) (τ : SpinConfiguration N) : ℝ :=
  ∫ η : Pattern N S, Real.exp (β * (bulk S (fillRegion S τ η) + link S (fillRegion S τ η) τ))
    ∂(Measure.pi fun _ : ↥S => sphereLaw N)

/-- The mean over the exterior of `S`, reweighted by the spins of `σ` in `S`. -/
def tilt (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration N)) (S : Finset Site)
    (F : SpinConfiguration N → ℝ) (σ : SpinConfiguration N) : ℝ :=
  ∫ τ, F τ * (Real.exp (β * link S σ τ) / normalizer β S τ) ∂ν.toMeasure

/-- The smooth version of the mean of an exterior reading `F` given the spins
in `S`. It reads only the inner boundary of `S`. -/
def predict (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration N)) (S : Finset Site)
    (F : SpinConfiguration N → ℝ) (σ : SpinConfiguration N) : ℝ :=
  tilt β ν S F σ / tilt β ν S (fun _ => 1) σ

/-- The average of the predictions over a random finite set. -/
def rough (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration N)) (M : ℕ) (w : Finset Site → ℝ)
    (F : SpinConfiguration N → ℝ) (σ : SpinConfiguration N) : ℝ :=
  ∑ S ∈ (box M).powerset, w S * predict β ν S F σ

end Predict

section Input

/-- The truncated two-point functions of both colours decay in the mean over
the environment, continuity/scalar-variance/field.md, (3). -/
def SignDecay (β : ℝ) (E : Axes N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ x y : Site,
    ∫ σ, (covariance β 0 (amplitude E.p σ) x y + covariance β 0 (amplitude E.q σ) x y)
      ∂ν.toMeasure ≤ C * Real.exp (-(c * dist x y ^ (1/4 : ℝ)))

/-- A square of radius `D` in the plane `x 0 = n`. -/
def patch (n : ℤ) (D : ℕ) : Set Site := {x | x 0 = n ∧ |x 1| ≤ D ∧ |x 2| ≤ D}

/-- A large square of a plane predicts as well as the whole plane,
continuity/scalar-variance/aperture.md, (1). -/
def PatchBound (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∃ C : ℝ, ∀ (n : ℤ) (D : ℕ) (c : ℝ) (F : SpinConfiguration N → ℝ), 12 ≤ D →
    IsProbe {x | x 0 ≤ n - 3 ∧ 3 * (n - x 0) ≤ D ∧ 3 * |x 1| ≤ D ∧ 3 * |x 2| ≤ D} c F →
      ∫ σ, (given ν (level 0 n) F σ - given ν (patch n D) F σ) ^ 2 ∂ν.toMeasure ≤ C / D * c ^ 2

end Input

section Result

/-- Random weights of the environment, a translation covariant family with
moments of all orders. -/
structure IsWeight (E : Axes N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (K : Site → SpinConfiguration N → ℝ) : Prop where
  measurable : ∀ x, Measurable (K x)
  one_le : ∀ x η, 1 ≤ K x η
  covariant : ∀ x η, K x η = K 0 fun y => η (x + y)
  moment : ∀ p : ℕ, Integrable (fun η => K 0 η ^ p) (shade E ν).toMeasure

/-- The rough cuts of the box and their budget. The family `w ε R` of random
sets does not depend on the readings, and the weights `K` depend neither on
the readings nor on `ε` and `R`. The derivatives `D R x` are the quadrant
derivatives of the mean of the averaged prediction given the environment. -/
structure IsBudget (β : ℝ) (E : Axes N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (K : Site → SpinConfiguration N → ℝ) (w : ℕ → Finset Site → ℝ) (ε C : ℝ)
    (F : ℕ → SpinConfiguration N → ℝ) (D : ℕ → Site → SpinConfiguration N → ℝ) : Prop where
  gradient : ∀ᶠ R in atTop,
    HasGradient E ν (quench β 0 E (rough β ν (extent R) (w R) (F R))) (D R)
  close : ∀ᶠ R in atTop, ∫ σ, (rough β ν (extent R) (w R) (F R) σ -
    given ν (level 0 0) (F R) σ) ^ 2 ∂ν.toMeasure ≤ C * ε
  budget : ∀ᶠ R : ℕ in atTop, ∑' x, ∫⁻ η, ‖D R x η / K x η‖ₑ ^ 2 ∂(shade E ν).toMeasure ≤
    ENNReal.ofReal (C / (ε * R ^ 2))
  outside : ∀ P : ℕ, ∀ᶠ R : ℕ in atTop,
    ∑' x : ↥(band (extent R) (inset ε R))ᶜ,
      (∫⁻ η, ‖D R x η‖ₑ ^ 2 ∂(shade E ν).toMeasure) ^ (1/2 : ℝ) ≤
        ENNReal.ofReal ((R:ℝ) ^ (-(P:ℝ)))

/-- One family of rough cuts and one weight serve all windows. -/
def HasRoughCut (β : ℝ) (E : Axes N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∃ (w : ℝ → ℕ → Finset Site → ℝ) (K : Site → SpinConfiguration N → ℝ),
    (∀ ε ∈ Set.Ioo (0:ℝ) (1/4), ∀ᶠ R in atTop,
      IsMixture (extent R) (inset ε R) (w ε R)) ∧ IsWeight E ν K ∧
    ∀ F, IsWindow ν F → ∃ C : ℝ, ∀ ε ∈ Set.Ioo (0:ℝ) (1/4), ∃ D,
      IsBudget β E ν K (w ε) ε C F D

end Result

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut
end
