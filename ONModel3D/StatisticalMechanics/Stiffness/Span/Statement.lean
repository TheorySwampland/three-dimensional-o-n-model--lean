module

public import ONModel3D.StatisticalMechanics.Stiffness.Stem.Statement
public import ONModel3D.StatisticalMechanics.Stiffness.Retain.Statement
public import ONModel3D.StatisticalMechanics.Stiffness.Geometry.Cube
public import ONModel3D.StatisticalMechanics.Stiffness.Color.Law

/-! Representatives of the bonds and the weights of the detours, for amplitudes
without a lower bound, continuity/span.md sections 3 and 4, for any number of
components.

Every bond chooses one of its two ends. The weight of a site is a finite
combination of sums and inverses of the conductances in a fixed window, so it
is a smooth function of the heights where these are positive. Sums stand for
the maxima and sums of inverses for the minima of the source. This changes the
weight by a constant factor only.

The heights of the two colours enter as two arrays x and y. In the environment
they are the conditional means at zero field. The raised heights are the means
with positive signs outside a finite region Λ, and they only read the
amplitudes in Λ and at its neighbours. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Span

open MeasureTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open Color (amplitude covariance height plusBox shade swirlAt)
open Directional (adjacent)
open Stiffness.Geometry (bondsIn)
open Mark (Axes)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped InnerProductSpace

variable {N : ℕ+}

section Circuit

variable (β : ℝ) (x y : Site → ℝ)

/-- The conductance between two neighbours, the sum of the two jump rates. -/
def conduct (u v : Site) : ℝ := β * (y u * x v + y v * x u)

/-- The six unit steps. -/
def step (d : Fin 3 × Bool) : Site := if d.2 then Pi.single d.1 1 else -Pi.single d.1 1

/-- The resistance of the first n bonds of the ray from u in the direction d. -/
def ray (n : ℕ) (u : Site) (d : Fin 3 × Bool) : ℝ :=
  ∑ k ∈ Finset.range n, (conduct β x y (u + k • step d) (u + (k + 1) • step d))⁻¹

/-- The conductance of the six rays from u in parallel. -/
def fan (n : ℕ) (u : Site) : ℝ := ∑ d, (ray β x y n u d)⁻¹

/-- The sites at distance exactly l from i. -/
def sphere (i : Site) (l : ℕ) : Finset Site :=
  (move i (box l)).filter fun z => ∃ k, |z k - i k| = l

/-- The total resistance of the bonds in the sphere of radius l around i. -/
def shell (i : Site) (l : ℕ) : ℝ :=
  ∑ e ∈ bondsIn (sphere i l), (conduct β x y e.1 (target e))⁻¹

/-- The conductance of the spheres with radii between n and 2 n. -/
def hub (n : ℕ) (i : Site) : ℝ := ∑ l ∈ Finset.Icc n (2 * n), (shell β x y i l)⁻¹

/-- The constant four. It is irreducible, so that the elaborator does not list
the sites of a box of this radius. -/
@[irreducible] def margin : ℕ := 4

/-- The bonds with both ends within distance four of a site. -/
def near (i : Site) : Finset LatticeBond := bondsIn (move i (box margin))

/-- The radius of the window around a site which its weight reads. -/
def reach (n : ℕ) : ℕ := 3 * n + 5

/-- The weight of a site, continuity/span.md (6). -/
def weight (n : ℕ) (i : Site) : ℝ :=
  1 + (hub β x y n i)⁻¹ +
    ∑ e ∈ near i, (fan β x y (3 * n) e.1 + fan β x y (3 * n) (target e))⁻¹ +
      ((∑ z ∈ adjacent i, x z)⁻¹ + (∑ z ∈ adjacent i, y z)⁻¹)

/-- The representative of a bond, the end with the larger conductance of its
rays. A tie is decided for the first end. -/
def pick (n : ℕ) (e : LatticeBond) : Site :=
  if fan β x y (3 * n) (target e) ≤ fan β x y (3 * n) e.1 then e.1 else target e

/-- The energy of a function in the window around a site. -/
def energyNear (n : ℕ) (i : Site) (u : Site → ℝ) : ℝ :=
  ∑ e ∈ bondsIn (move i (box (reach n))),
    conduct β x y e.1 (target e) * (u (target e) - u e.1) ^ 2

end Circuit

section Environment

variable (β : ℝ) (E : Axes N) (n : ℕ)

/-- The conditional mean of a coordinate with positive signs outside Λ. -/
def raised (Λ : Finset Site) (a : Site → ℝ) (z : Site) : ℝ :=
  a z * plusBox β 0 a Λ fun ω => sign (ω z)

/-- The weight of a site in an environment. -/
def cost (i : Site) (η : SpinConfiguration N) : ℝ :=
  weight β (height β 0 (amplitude E.p η)) (height β 0 (amplitude E.q η)) n i

/-- The weight of a site with positive signs of both colours outside Λ. -/
def raisedCost (Λ : Finset Site) (i : Site) (η : SpinConfiguration N) : ℝ :=
  weight β (raised β Λ (amplitude E.p η)) (raised β Λ (amplitude E.q η)) n i

/-- The representative of a bond in an environment. -/
def agent (e : LatticeBond) (η : SpinConfiguration N) : Site :=
  pick β (height β 0 (amplitude E.p η)) (height β 0 (amplitude E.q η)) n e

/-- The energy of a function near a site in an environment. -/
def energyAt (i : Site) (u : Site → ℝ) (η : SpinConfiguration N) : ℝ :=
  energyNear β (height β 0 (amplitude E.p η)) (height β 0 (amplitude E.q η)) n i u

/-- The environments with both coordinates positive on a set of sites. -/
def inner (S : Set Site) : Set (SpinConfiguration N) :=
  {η | ∀ z ∈ S, 0 < ⟪E.p, (η z).val⟫_ℝ ∧ 0 < ⟪E.q, (η z).val⟫_ℝ}

end Environment

section Claim

variable (β : ℝ) (E : Axes N) (ν : ProbabilityMeasure (SpinConfiguration N)) (n : ℕ)

/-- The truncated two-point function of the signs on one axis has a stretched
exponential bound in the mean, continuity/scalar-variance/field.md (3). -/
def HasDecay (v : SpinSpace N) : Prop :=
  ∃ C c : ℝ, 0 < c ∧ ∀ x z : Site, ∫ η, covariance β 0 (amplitude v η) x z ∂(shade E ν).toMeasure ≤
    C * Real.exp (-(c * dist x z ^ (1/4 : ℝ)))

/-- continuity/span.md (1): at sites with mutual distances at least log s, all
weights exceed s with probability at most C s ^ (-(9/5) l). -/
def HasJointTail : Prop :=
  ∀ l : ℕ, ∃ C : ℝ, ∀ s : ℝ, 2 ≤ s → ∀ i : Fin l → Site,
    (∀ j k, j ≠ k → Real.log s ≤ dist (i j) (i k)) →
      (shade E ν).toMeasure.real {η | ∀ j, s < cost β E n (i j) η} ≤ C * s ^ (-(9/5 * l) : ℝ)

/-- The weights have uniform moments of every order below 9/5. -/
def HasMoments : Prop :=
  ∀ p : ℝ, 0 < p → p < 9/5 → ∃ C : ℝ, ∀ i,
    Integrable (fun η => cost β E n i η ^ p) (shade E ν).toMeasure ∧
      ∫ η, cost β E n i η ^ p ∂(shade E ν).toMeasure ≤ C

/-- continuity/span.md (2): the representatives of two bonds within distance
four of a site. -/
def JoinsBonds : Prop :=
  ∃ C : ℝ, ∀ᵐ η ∂(shade E ν).toMeasure, ∀ (u : Site → ℝ) (i : Site),
    ∀ e ∈ near i, ∀ f ∈ near i,
      (u (agent β E n e η) - u (agent β E n f η)) ^ 2 ≤
        C * cost β E n i η * energyAt β E n i u η

/-- continuity/span.md (3): a site and the representative of any of its bonds,
at the price of the heights at the site. The source takes the bond in the first
direction. -/
def JoinsSites : Prop :=
  ∃ C : ℝ, ∀ᵐ η ∂(shade E ν).toMeasure, ∀ (u : Site → ℝ) (i : Site) (k : Fin 3),
    (height β 0 (amplitude E.p η) i ^ 2 + height β 0 (amplitude E.q η) i ^ 2) *
      (u i - u (agent β E n (i, k) η)) ^ 2 ≤ C * cost β E n i η * energyAt β E n i u η

/-- continuity/span.md (7): positive signs outside a region which contains the
window and a margin l lower the weight by little in the mean. -/
def HasPinning : Prop :=
  ∃ C c : ℝ, 0 < c ∧ ∀ (Λ : Finset Site) (i : Site) (l : ℕ), move i (box (reach n + l)) ⊆ Λ →
    (∀ᵐ η ∂(shade E ν).toMeasure, raisedCost β E n Λ i η ∈ Set.Icc 1 (cost β E n i η)) ∧
      Integrable (fun η => cost β E n i η - raisedCost β E n Λ i η) (shade E ν).toMeasure ∧
        ∫ η, (cost β E n i η - raisedCost β E n Λ i η) ∂(shade E ν).toMeasure ≤
          C * Real.exp (-(c * (l:ℝ) ^ (1/4 : ℝ)))

/-- continuity/span.md (8) with p = 5/4: where all amplitudes read are positive,
the raised weight has continuous quadrant derivatives. With the factor of both
amplitudes they are small far from the site, uniformly in the region. -/
def HasSlopes : Prop :=
  ∃ C c : ℝ, 0 < c ∧ ∀ (Λ : Finset Site) (i : Site), move i (box (reach n)) ⊆ Λ →
    ContinuousOn (raisedCost β E n Λ i) (inner E (neighborhood Λ : Set Site)) ∧
      ∃ D : Site → SpinConfiguration N → ℝ, (∀ k ∉ neighborhood Λ, ∀ η, D k η = 0) ∧ ∀ k,
        ContinuousOn (D k) (inner E (neighborhood Λ : Set Site)) ∧
          (∀ η ∈ inner E (neighborhood Λ : Set Site),
            HasDerivAt (fun θ => raisedCost β E n Λ i (swirlAt E k θ η)) (D k η) 0) ∧
            ∫⁻ η, ENNReal.ofReal
                |amplitude E.p η k * amplitude E.q η k * D k η| ^ (5/4 : ℝ) ∂(shade E ν).toMeasure ≤
              ENNReal.ofReal (C * Real.exp (-(c * dist i k ^ (1/4 : ℝ))))

/-- The results of continuity/span.md at one scale n for all sites. -/
structure HasSpan : Prop where
  positive : ∀ᵐ η ∂(shade E ν).toMeasure, ∀ z,
    0 < height β 0 (amplitude E.p η) z ∧ 0 < height β 0 (amplitude E.q η) z
  measurable : ∀ i, Measurable (cost β E n i)
  measurable_raised : ∀ Λ i, Measurable (raisedCost β E n Λ i)
  tail : HasJointTail β E ν n
  moment : HasMoments β E ν n
  bond : JoinsBonds β E ν n
  site : JoinsSites β E ν n
  pinning : HasPinning β E ν n
  slope : HasSlopes β E ν n

end Claim

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Span
end
