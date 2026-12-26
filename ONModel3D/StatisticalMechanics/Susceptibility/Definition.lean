module

public import ONModel3D.Definition.HomogeneousField
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic

/-!
# Spin susceptibility and the pressure of an imaginary rotation

The temperature set is defined by nonsummability in a stationary Gibbs
state. The equality with the periodic susceptibility criterion is given in
the linked threshold result. The chemical potential couples one internal
plane to bonds in the time direction.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility

open Filter MeasureTheory
open scoped InnerProductSpace Topology

variable {N : ℕ+}

/-- Full spin correlation, with no subtraction of the magnetization. -/
def correlation (ν : ProbabilityMeasure (SpinConfiguration N)) (x : Site) : ℝ :=
  ∫ σ, ⟪(σ 0).val, (σ x).val⟫_ℝ ∂ν.toMeasure

/-- Susceptibility in the centered cube, including its origin. -/
def boxSum (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ) : ℝ :=
  ∑ x ∈ box R, correlation ν x

/-- The set of inverse temperatures with divergent susceptibility.
No shape of this set is presumed. -/
def divergenceSet (N : ℕ+) : Set ℝ :=
  {β | 0 < β ∧ ∃ ν : ProbabilityMeasure (SpinConfiguration N),
    IsTranslationInvariant ν ∧ IsGibbsState β ν ∧ ¬ Summable (correlation ν)}

/-- The summand in the second spatial moment for the spin component
along `u`. For the transverse response, `u` is perpendicular to the field. -/
def transverseMoment (ν : ProbabilityMeasure (SpinConfiguration N)) (u : Spin N)
    (x : Site) : ℝ :=
  (∑ k, (x k : ℝ) ^ 2) *
    ∫ σ, ⟪u.val, (σ 0).val⟫_ℝ * ⟪u.val, (σ x).val⟫_ℝ ∂ν.toMeasure

/-- Positive-field angular response in three lattice dimensions.
The field couples as h times the spin, without another factor of β. -/
def fieldStiffness (ν : ProbabilityMeasure (SpinConfiguration N)) (u : Spin N)
    (h : ℝ) : ℝ :=
  h ^ 2 / 6 * ∑' x, transverseMoment ν u x

/-- Periodic square cross section. The first coordinate is time.
An offset of three starts both limits above the short periods. -/
abbrev Prism (n L : ℕ) : Type := ZMod (n + 3) × ZMod (L + 3) × ZMod (L + 3)

/-- The three positive unit displacements of the prism. -/
def step {n L : ℕ} (d : Fin 3) : Prism n L :=
  ![(1, 0, 0), (0, 1, 0), (0, 0, 1)] d

/-- Scalar product after a rotation of the second spin by the imaginary
angle -iμ in the plane of coordinates i and j. -/
def bond (i j : Fin N) (μ : ℝ) (s t : Spin N) : ℂ :=
  let p := s.val i * t.val i + s.val j * t.val j
  let w := s.val i * t.val j - s.val j * t.val i
  ((⟪s.val, t.val⟫_ℝ + (Real.cosh μ - 1) * p : ℝ) : ℂ) +
    Complex.I * (Real.sinh μ * w : ℝ)

/-- The angle is applied on each positive time bond, once per lattice site. -/
def partition (β : ℝ) (i j : Fin N) (μ : ℝ) (n L : ℕ) : ℂ :=
  ∫ σ : Prism n L → Spin N,
    Complex.exp ((β : ℂ) * ∑ x, ∑ d : Fin 3,
      bond i j (if d = 0 then μ else 0) (σ x) (σ (x + step d)))
    ∂(Measure.pi fun _ : Prism n L => sphereLaw N)

/-- The pressure gain is taken first at infinite time and then at infinite
transverse width. The fixed-density energy is its convex conjugate. -/
def IsPressurePair (β : ℝ) (i j : Fin N) (g e : ℝ → ℝ) : Prop :=
  (∀ μ n L, (partition β i j μ n L).im = 0 ∧ 0 < (partition β i j μ n L).re) ∧
  (∀ μ, ∃ p : ℕ → ℝ,
    (∀ L, Tendsto (fun n =>
        Real.log ((partition β i j μ n L).re / (partition β i j 0 n L).re) /
          (Fintype.card (Prism n L) : ℝ)) atTop (𝓝 (p L))) ∧
    Tendsto p atTop (𝓝 (g μ))) ∧
  ∀ v, IsLUB (Set.range fun μ => μ * v - g μ) (e v)

/-- Uniform bounds on partial sums of both nonnegative series, starting
at j = 1. Positivity excludes the totalized negative power at zero. -/
def DyadicBound (g e : ℝ → ℝ) (C : ℝ) : Prop :=
  (∀ x : ℝ, 0 < x → 0 < g x ∧ 0 < e x) ∧
  ∀ m : ℕ, (∑ j ∈ Finset.Icc 1 m,
    let r := (2 : ℝ) ^ j
    (r ^ (34 / 9 : ℝ) * g r⁻¹) ^ (-(9 / 8 : ℝ)) +
    (r ^ (34 / 25 : ℝ) * e r⁻¹) ^ (25 / 8 : ℝ)) ≤ C

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility
end
