module

public import ONModel3D.StatisticalMechanics.Stiffness.Shell.Statement
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! The balanced potential and its mean square in thin slabs far outside the
source, continuity/balance.md, continuity/strip-tail.md and continuity/variable.md
sections 3 and 4, for any number of components.

Two random coefficients, which read the environment near the source only, remove
the mean of the source with the heights as weights. The coefficients tend to one
and to zero, so locally the balanced potential is the potential itself and it
obeys the same transport identity up to a small error. Far away its spatial
averages are small, and its mean square in a slab is at most the relative
thickness times a negative power of the distance. The constants do not depend on
the scale, the distance or the slab. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip

open Filter MeasureTheory
open Color
open Mark (Axes)
open Stiffness.Compact (bulk sample Within)
open QuantumFieldTheory.SpinField.Critical (RealTest)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped InnerProductSpace Topology

variable {N : ℕ+}

section Coefficient

/-- The region with positive exterior signs, twice as large as the source. -/
def zone (L R : ℕ) : Finset Site := box (2 * (L * R))

variable (β : ℝ) (E : Axes N)

/-- The mean of the raised heights over the source, with a weight g. -/
def mass (L R : ℕ) (g : Site → ℝ) (η : SpinConfiguration N) : ℝ :=
  (∑ x ∈ box (L * R), g x * Span.raised β (zone L R) (amplitude E.p η) x) / (R:ℝ) ^ 3

/-- The mean of the raised weights of the sites over the source. -/
def load (n L R : ℕ) (η : SpinConfiguration N) : ℝ :=
  (∑ x ∈ box (L * R), Span.raisedCost β E n (zone L R) x η) / (R:ℝ) ^ 3

/-- A smooth function which is one if a ≥ 2 c and d ≤ d₀, and zero if a ≤ c or d ≥ 2 d₀. -/
def gate (c d₀ a d : ℝ) : ℝ :=
  Real.smoothTransition (a / c - 1) * Real.smoothTransition (2 - d / d₀)

variable (n : ℕ) (c d₀ : ℝ) (L R : ℕ)

/-- The coefficient of the potential, balance.md (3). -/
def lead (η : SpinConfiguration N) : ℝ :=
  gate c d₀ (mass β E L R 1 η) (load β E n L R η)

/-- The coefficient of the potential of the constant source, balance.md (3). -/
def offset (g : Site → ℝ) (η : SpinConfiguration N) : ℝ :=
  lead β E n c d₀ L R η * (mass β E L R g η / mass β E L R 1 η)

/-- The balanced potential. -/
def balanced (g : Site → ℝ) (x : Site) (η : SpinConfiguration N) : ℝ :=
  lead β E n c d₀ L R η * bulk β E R (box (L * R)) g x η -
    offset β E n c d₀ L R g η * bulk β E R (box (L * R)) 1 x η

/-- The part of the velocity from the conditional covariance of the signs. -/
def short (g : Site → ℝ) (x : Site) (η : SpinConfiguration N) : ℝ :=
  magnet β 0 (amplitude E.q η) x *
    ((∑ y ∈ box (L * R), amplitude E.p η y * covariance β 0 (amplitude E.p η) x y * g y) /
      (R:ℝ) ^ 2)

/-- The same combination for the short part. -/
def balancedShort (g : Site → ℝ) (x : Site) (η : SpinConfiguration N) : ℝ :=
  lead β E n c d₀ L R η * short β E L R g x η - offset β E n c d₀ L R g η * short β E L R 1 x η

end Coefficient

section Input

variable (β : ℝ) (E : Axes N)

/-- The local source of a potential, the quadrant derivative of the sum of the
heights with the weights g, with the opposite sign and divided by the square of the scale. -/
def source (R : ℕ) (Q : Finset Site) (g : Site → ℝ) (x : Site) (η : SpinConfiguration N) : ℝ :=
  amplitude E.q η x * pull β 0 (amplitude E.p η) Q g x / (R:ℝ) ^ 2

/-- The equation of the marked potential at a single site,
continuity/scalar-variance/potential.md (4) at zero field. -/
def Solves : Prop :=
  ∀ (R : ℕ) (Q : Finset Site) (g : Site → ℝ) (S : Finset Site), 1 ≤ R →
    Walk.Relaxes β E S (bulk β E R Q g) (source β E R Q g)

end Input

section Output

variable (β : ℝ) (E : Axes N) (ν : ProbabilityMeasure (SpinConfiguration N)) (n : ℕ) (c d₀ : ℝ)
  (L : ℕ)

/-- Moments of every order at a site, uniformly in the scale and in the source. -/
def HasMoments : Prop :=
  ∀ q : ℕ, ∃ C : ℝ, ∀ R : ℕ, 1 ≤ R → ∀ g : Site → ℝ, (∀ x, |g x| ≤ 1) → ∀ x,
    Integrable (fun η => |balanced β E n c d₀ L R g x η| ^ q) (shade E ν).toMeasure ∧
      ∫ η, |balanced β E n c d₀ L R g x η| ^ q ∂(shade E ν).toMeasure ≤ C

/-- On a box of the size of the scale the balanced potential of a smooth source of
mean zero is close to the potential in every finite order. -/
def IsClose : Prop :=
  ∀ g : RealTest, Within L g → (∀ x, |g x| ≤ 1) → ∫ x, g x = 0 → ∀ M q : ℕ, 1 ≤ q →
    Tendsto (fun R : ℕ => (∑ x ∈ box (M * R), ∫ η, |balanced β E n c d₀ L R (sample R g) x η -
      bulk β E R (box (L * R)) (sample R g) x η| ^ q ∂(shade E ν).toMeasure) / (R:ℝ) ^ 3) atTop (𝓝 0)

/-- The transport identity (1) of balance.md. The error is small compared with the
norm of order six of the reading G. -/
def TransportsBalanced : Prop :=
  ∀ g : RealTest, Within L g → (∀ x, |g x| ≤ 1) → ∫ x, g x = 0 →
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ R : ℕ in atTop, ∀ (G : SpinConfiguration N → ℝ)
      (D : Site → SpinConfiguration N → ℝ) (B : ℝ), HasGradient E ν G D → 0 ≤ B →
        MemLp G 6 (shade E ν).toMeasure → ∫ η, G η ^ 6 ∂(shade E ν).toMeasure ≤ B ^ 6 →
          Summable (fun x => ∫ η, (Walk.speed β E x η * balanced β E n c d₀ L R (sample R g) x η +
            balancedShort β E n c d₀ L R (sample R g) x η) * D x η ∂(shade E ν).toMeasure) ∧
          |(∑' x, ∫ η, (Walk.speed β E x η * balanced β E n c d₀ L R (sample R g) x η +
              balancedShort β E n c d₀ L R (sample R g) x η) * D x η ∂(shade E ν).toMeasure) /
                √(R:ℝ) -
            ∫ σ, G (cover E σ) * ((∑ y ∈ box (L * R), sample R g y * ⟪E.q - E.p, (σ y).val⟫_ℝ) /
              (R:ℝ) ^ (5/2 : ℝ)) ∂ν.toMeasure| ≤ e R * B

/-- The short part of the velocity is of order R ^ (-2) and decays away from the source,
in every moment of positive order. -/
def ShortDecay : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∃ C b : ℝ, 0 < b ∧ ∀ R : ℕ, 1 ≤ R → ∀ g : Site → ℝ, (∀ x, |g x| ≤ 1) → ∀ (x : Site)
    (l : ℕ), (∀ y ∈ box (L * R), (l:ℝ) ≤ dist x y) →
      Integrable (fun η => |(R:ℝ) ^ 2 * balancedShort β E n c d₀ L R g x η| ^ q)
        (shade E ν).toMeasure ∧
      ∫ η, |(R:ℝ) ^ 2 * balancedShort β E n c d₀ L R g x η| ^ q ∂(shade E ν).toMeasure ≤
        C * Real.exp (-(b * (l:ℝ) ^ (1/4 : ℝ)))

/-- The sum of the squares of the averages over disjoint boxes of side R, balance.md (2).
The boxes are the translates of a half-open box by multiples of R. -/
def SmallMeans : Prop :=
  ∃ δ C l₀ : ℝ, 0 < δ ∧ ∀ᶠ R : ℕ in atTop, ∀ g : Site → ℝ, (∀ x, |g x| ≤ 1) → ∀ l : ℝ, l₀ ≤ l →
    l ≤ (R:ℝ) ^ (201/100 : ℝ) → ∀ S : Finset Site,
      (∀ z ∈ S, l * R / 2 ≤ dist ((R:ℤ) • z) 0 ∧ dist ((R:ℤ) • z) 0 ≤ 3 * l * R) →
        ∑ z ∈ S, ∫ η, ((∑ x ∈ Geometry.cube ((R:ℤ) • z) R, height β 0 (amplitude E.p η) x *
          balanced β E n c d₀ L R g x η) / (R:ℝ) ^ 3) ^ 2 ∂(shade E ν).toMeasure ≤ C * l ^ (-δ)

/-- The sites of a slab in the shell between the radii l R and 2 l R. -/
def ring (l ε : ℝ) (R : ℕ) (i : Fin 3) (s : ℝ) : Finset Site :=
  (box ⌊2 * l * R⌋₊).filter fun x => l * R ≤ dist x 0 ∧ |(x i : ℝ) - s| ≤ ε * R

/-- The mean square in a slab, continuity/variable.md (7). The weights K are
arbitrary with given bounds on their moments. -/
def SmallSlabs : Prop :=
  ∃ δ l₀ : ℝ, 0 < δ ∧ 1 ≤ l₀ ∧ ∀ κ : ℕ → ℝ, ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ᶠ R : ℕ in atTop,
    ∀ g : Site → ℝ, (∀ x, |g x| ≤ 1) → ∀ l : ℝ, l₀ ≤ l → l ≤ (R:ℝ) ^ (201/100 : ℝ) →
      ∀ (i : Fin 3) (s : ℝ) (K : Site → SpinConfiguration N → ℝ), (∀ x (p : ℕ),
        Integrable (fun η => |K x η| ^ p) (shade E ν).toMeasure ∧
          ∫ η, |K x η| ^ p ∂(shade E ν).toMeasure ≤ κ p) →
        (∑ x ∈ ring l ε R i s, ∫ η, K x η ^ 2 * Walk.speed β E x η ^ 2 *
          balanced β E n c d₀ L R g x η ^ 2 ∂(shade E ν).toMeasure) / (R:ℝ) ^ 3 ≤ C * ε * l ^ (-δ)

/-- The results on the balanced potential. -/
structure HasBalance : Prop where
  measurable : ∀ (R : ℕ) (g : Site → ℝ) (x : Site), Measurable (balanced β E n c d₀ L R g x)
  bounded : ∀ (R : ℕ) (g : Site → ℝ), ∃ B : ℝ, ∀ x η, |balanced β E n c d₀ L R g x η| ≤ B
  moment : HasMoments β E ν n c d₀ L
  close : IsClose β E ν n c d₀ L
  transport : TransportsBalanced β E ν n c d₀ L
  short : ShortDecay β E ν n c d₀ L
  average : SmallMeans β E ν n c d₀ L
  slab : SmallSlabs β E ν n c d₀ L

end Output

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip
end
