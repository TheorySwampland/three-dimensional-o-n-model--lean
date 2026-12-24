module

public import ONModel3D.StatisticalMechanics.Stiffness.Color.Statement
public import ONModel3D.StatisticalMechanics.Stiffness.Local.Region
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The logarithmic cost of the frozen means, continuity/stem.md sections 1 to 3
and continuity/span.md sections 1 and 2, for any number of components.

The means of the two colours in an environment are the products of an amplitude
and a mean sign. An event of probability exp (-P r) cannot make the logarithms
of these means differ by order r on a positive fraction of a box of size r. The
two mean signs, divided by the amplitudes, have inverse moments of every order
below three. At several distant centres the large values of the logarithms are
paid by the amplitudes near each centre.

All constants depend on the state and on the fixed parameters only, never on
the scale. Events are arbitrary measurable sets of spin configurations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem

open MeasureTheory
open Color (amplitude magnet height IsAligned)
open Mark (Axes)
open scoped Classical InnerProductSpace

variable {N : ℕ+}

section Colour

/-- The two-point function of the signs at frozen amplitudes in a region with
free boundary and without field. -/
def freeBox (β : ℝ) (Λ : Finset Site) (a : Site → ℝ) (x y : Site) : ℝ :=
  if h : x ∈ Λ ∧ y ∈ Λ then
    ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS.correlation
      (Local.pairs Λ (Frozen.bond β a)) 0 ⟨x, h.1⟩ ⟨y, h.2⟩
  else 0

/-- The free two-point function of the infinite volume. The values in the
regions increase with the region. -/
def free (β : ℝ) (a : Site → ℝ) (x y : Site) : ℝ := ⨆ Λ, freeBox β Λ a x y

/-- The free distance of two sites. -/
def distance (β : ℝ) (a : Site → ℝ) (x y : Site) : ℝ := -Real.log (free β a x y)

/-- The cost of a small amplitude. -/
def toll (a : Site → ℝ) (x : Site) : ℝ := -Real.log (a x)

/-- The cost of a small conditional mean, log (1 / x) or log (1 / y). -/
def depth (β : ℝ) (a : Site → ℝ) (x : Site) : ℝ := -Real.log (height β 0 a x)

end Colour

section Law

variable (β : ℝ)

/-- The free distance grows slower than the length, uniformly over all
translation-invariant Gibbs states and over all axes, continuity/stem.md (4). -/
def IsSublinear (N : ℕ+) (β : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ π : ProbabilityMeasure (SpinConfiguration N), IsTranslationInvariant π → IsGibbsState β π →
      ∀ (p : SpinSpace N) (i : Fin 3), ‖p‖ = 1 →
        Integrable (fun σ => distance β (amplitude p σ) 0 (Pi.single i (n : ℤ))) π.toMeasure ∧
          ∫ σ, distance β (amplitude p σ) 0 (Pi.single i (n : ℤ)) ∂π.toMeasure ≤ ε * n

variable (ν : ProbabilityMeasure (SpinConfiguration N))

/-- Under an event of probability exp (-P r), the costs of the means at two
points of a box of size r differ by o(r) in the mean, continuity/stem.md (6). -/
def IsFlat (p : SpinSpace N) : Prop :=
  (∀ x, Integrable (fun σ => depth β (amplitude p σ) x) ν.toMeasure) ∧
    ∀ L P ε : ℝ, 0 < L → 0 < P → 0 < ε → ∃ r₀ : ℝ, ∀ r : ℝ, r₀ ≤ r → ∀ (c : Site)
      (A : Set (SpinConfiguration N)), MeasurableSet A → Real.exp (-(P * r)) ≤ ν.toMeasure.real A →
        ∑ x ∈ move c (box ⌊L * r⌋₊), ∑ y ∈ move c (box ⌊L * r⌋₊),
          ∫ σ in A, |depth β (amplitude p σ) x - depth β (amplitude p σ) y| ∂ν.toMeasure ≤
            ε * r * (box ⌊L * r⌋₊).card ^ 2 * ν.toMeasure.real A

/-- The average cost of the mean over any positive fraction of a box of size r
exceeds ε r only with a probability below every exponential in r. -/
def IsShallow (p : SpinSpace N) : Prop :=
  ∀ L κ P ε : ℝ, 0 < L → 0 < κ → 0 < P → 0 < ε → ∃ r₀ : ℝ, ∀ r : ℝ, r₀ ≤ r →
    ∀ (c : Site) (S : Finset Site), S ⊆ move c (box ⌊L * r⌋₊) → κ * r ^ 3 ≤ S.card →
      ν.toMeasure.real {σ | ε * r * S.card ≤ ∑ x ∈ S, depth β (amplitude p σ) x} ≤
        Real.exp (-(P * r))

variable (E : Axes N)

/-- The product of the two mean signs, each divided by its amplitude. -/
def ratio (x y : Site) (σ : SpinConfiguration N) : ℝ :=
  magnet β 0 (amplitude E.p σ) x / amplitude E.p σ x *
    (magnet β 0 (amplitude E.q σ) y / amplitude E.q σ y)

/-- Inverse moments of every order below three, uniform in both sites,
continuity/stem.md (1). The sites may coincide. -/
def HasInverseMoments : Prop :=
  ∀ p : ℝ, 0 < p → p < 3 → ∃ C : ℝ, ∀ x y : Site,
    Integrable (fun σ => ratio β E x y σ ^ (-p)) ν.toMeasure ∧
      ∫ σ, ratio β E x y σ ^ (-p) ∂ν.toMeasure ≤ C

/-- A small inverse moment of the means and of the velocity v = M N. -/
def HasSmallMoments : Prop :=
  ∃ q C : ℝ, 0 < q ∧ ∀ x : Site,
    (Integrable (fun σ => height β 0 (amplitude E.p σ) x ^ (-q)) ν.toMeasure ∧
      ∫ σ, height β 0 (amplitude E.p σ) x ^ (-q) ∂ν.toMeasure ≤ C) ∧
    (Integrable (fun σ => height β 0 (amplitude E.q σ) x ^ (-q)) ν.toMeasure ∧
      ∫ σ, height β 0 (amplitude E.q σ) x ^ (-q) ∂ν.toMeasure ≤ C) ∧
    Integrable (fun σ => (magnet β 0 (amplitude E.p σ) x *
      magnet β 0 (amplitude E.q σ) x) ^ (-q)) ν.toMeasure ∧
      ∫ σ, (magnet β 0 (amplitude E.p σ) x * magnet β 0 (amplitude E.q σ) x) ^ (-q)
        ∂ν.toMeasure ≤ C

/-- The cost T = A + B of both amplitudes at the scale s, continuity/span.md
section 2, with A = 2 log (1 / a) / s and B = 2 log (1 / b) / s. -/
def expense (s : ℝ) (σ : SpinConfiguration N) (x : Site) : ℝ :=
  2 * (toll (amplitude E.p σ) x + toll (amplitude E.q σ) x) / s

/-- The cost X + Y of both means at the scale s. -/
def need (s : ℝ) (σ : SpinConfiguration N) (x : Site) : ℝ :=
  (depth β (amplitude E.p σ) x + depth β (amplitude E.q σ) x) / s

/-- A centre is good if the amplitudes in the box of radius K cost at most 3.85,
and the means at all points of the box of radius H cost at most ζ more than the
amplitudes in the box of radius J around the point, continuity/span.md (5). -/
def Good (ζ : ℝ) (J H K : ℕ) (s : ℝ) (c : Site) (σ : SpinConfiguration N) : Prop :=
  ∑ x ∈ move c (box K), expense E s σ x ≤ 77 / 20 ∧
    ∀ u ∈ move c (box H), need β E s σ u ≤ ∑ x ∈ move u (box J), expense E s σ x + ζ

/-- At l centres with mutual distances at least s - D, the event that no centre
is good has probability at most exp (-1.9 l s). The radius J depends only on
the state and on ζ, and the radii H and K are arbitrary. -/
def IsLocal : Prop :=
  ∀ ζ : ℝ, 0 < ζ → ∃ J : ℕ, ∀ (H K l : ℕ) (D : ℝ), ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, s₀ ≤ s →
    ∀ c : Fin l → Site, (∀ i j, i ≠ j → s - D ≤ dist (c i) (c j)) →
      ν.toMeasure.real {σ | ∀ i, ¬ Good β E ζ J H K s (c i) σ} ≤ Real.exp (-(19 / 10 * l * s))

/-- The conditional form of continuity/span.md section 2. Under an event of
probability at least exp (-1.85 l s) some centre is good up to a small
conditional probability. -/
def IsLocalGiven : Prop :=
  ∀ ζ : ℝ, 0 < ζ → ∃ J : ℕ, ∀ (H K l : ℕ) (D ε : ℝ), 1 ≤ l → 0 < ε → ∃ s₀ : ℝ, 0 < s₀ ∧
    ∀ s : ℝ, s₀ ≤ s → ∀ c : Fin l → Site, (∀ i j, i ≠ j → s - D ≤ dist (c i) (c j)) →
      ∀ A : Set (SpinConfiguration N), Real.exp (-(37 / 20 * l * s)) ≤ ν.toMeasure.real A →
        ν.toMeasure.real (A ∩ {σ | ∀ i, ¬ Good β E ζ J H K s (c i) σ}) ≤
          ε * ν.toMeasure.real A

end Law

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem
end
