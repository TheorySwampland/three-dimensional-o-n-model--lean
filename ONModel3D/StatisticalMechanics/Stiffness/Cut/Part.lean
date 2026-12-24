module

public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Statement

/-! The four independent parts of the budget of a rough cut: the law of the
random set, the smooth prediction from a finite set, the covariances of the two
sign fields at a fixed environment, and the quadrant derivatives of a mean over
the signs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut

open Filter MeasureTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open Mark (Axes)
open Color (cover shade quench amplitude paint swirlAt HasGradient)
open Markov (given)
open Directional (adjacent)
open scoped InnerProductSpace Topology ENNReal

variable {N : ℕ+}

section Set

/-- The cube of radius `r` around `x`. -/
def cell (x : Site) (r : ℕ) : Finset Site := Finset.Icc (fun i => x i - r) (fun i => x i + r)

/-- The sites of `S` with a neighbour outside `S`. -/
def frontier (S : Finset Site) : Finset Site := {x ∈ S | ∃ y ∈ adjacent x, y ∉ S}

/-- The frontier of `S` meets the cube of radius `r` around `x`. -/
def IsNear (S : Finset Site) (x : Site) (r : ℕ) : Prop := ∃ y ∈ frontier S, y ∈ cell x r

/-- The largest and the smallest set between the faces and the band. -/
def outer (M : ℕ) : Finset Site := {x ∈ box M | 0 ≤ rim M x}

def inner (M n : ℕ) : Finset Site := {x ∈ box M | (n:ℤ) ≤ rim M x}

open scoped Classical in
/-- The mean over the random set of the square root of the increment of `W` on
the cube of radius `r` around `x`, where the frontier meets this cube. -/
def jump (M : ℕ) (w W : Finset Site → ℝ) (x : Site) (r : ℕ) : ℝ :=
  ∑ S ∈ (box M).powerset, w S *
    if IsNear S x r then √(W (S ∪ cell x r) - W (S \ cell x r)) else 0

/-- The local increments of every monotone function `W` of the set, square summed
over all sites, cost a power of the radius only,
continuity/plane-stiffness.md, (6). -/
def HasLocalJumps (w : ℝ → ℕ → Finset Site → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ q : ℕ, ∀ ε ∈ Set.Ioo (0:ℝ) (1/4), ∀ᶠ R : ℕ in atTop,
    ∀ (W : Finset Site → ℝ) (ω : ℝ),
      (∀ S T, inner (extent R) (inset ε R) ⊆ S → S ⊆ T → T ⊆ outer (extent R) → W S ≤ W T) →
      W (outer (extent R)) - W (inner (extent R) (inset ε R)) ≤ ω →
      ∀ j : ℕ, (2:ℝ) ^ j ≤ (R:ℝ) ^ (1/8 : ℝ) →
        ∑ x ∈ box (2 * extent R), jump (extent R) (w ε R) W x (2 * 2 ^ j) ^ 2 ≤
          C * (2 ^ j) ^ q * ω / (ε * R) ^ 2

end Set

section Predict

variable (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration N))

/-- The square norm of the prediction of `F` from `U`. -/
def gain (F : SpinConfiguration N → ℝ) (U : Set Site) : ℝ :=
  ∫ σ, given ν U F σ ^ 2 ∂ν.toMeasure

/-- The explicit prediction is a continuous version of the conditional mean
which reads only the frontier. -/
def HasPrediction : Prop :=
  ∀ (S : Finset Site) (F : SpinConfiguration N → ℝ), Continuous F →
    DependsOn F ((S : Set Site)ᶜ) →
      Continuous (predict β ν S F) ∧ predict β ν S F =ᵐ[ν.toMeasure] given ν S F ∧
      DependsOn (predict β ν S F) (frontier S : Set Site) ∧
      ∀ B, (∀ σ, |F σ| ≤ B) → ∀ σ, |predict β ν S F σ| ≤ B

/-- The rotation of one spin on the frontier changes the prediction by at most
the gain of the cube around it, continuity/plane-stiffness.md, before (6). -/
def HasRotation : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (E : Axes N) (S : Finset Site) (F : SpinConfiguration N → ℝ),
    Continuous F → DependsOn F ((S : Set Site)ᶜ) →
      ∃ D : Site → SpinConfiguration N → ℝ, (∀ x, Continuous (D x)) ∧
        (∀ x σ, HasDerivAt (fun θ => predict β ν S F (swirlAt E x θ σ)) (D x σ) 0) ∧
        (∀ x ∉ frontier S, ∀ σ, D x σ = 0) ∧
        ∀ x, ∫ σ, D x σ ^ 2 ∂ν.toMeasure ≤ C * (gain ν F ↑(S ∪ cell x 1) - gain ν F S)

end Predict

section Sign

/-- The signs of the two colours. -/
abbrev Signs : Type := (Site → Bool) × (Site → Bool)

/-- The law of the two independent sign fields at a fixed environment. -/
def signLaw (β : ℝ) (E : Axes N) (η : SpinConfiguration N) : Measure Signs :=
  (Frozen.law β 0 (amplitude E.p η)).toMeasure.prod (Frozen.law β 0 (amplitude E.q η)).toMeasure

/-- A function of the signs in `B`. -/
def ReadsSigns (f : Signs → ℝ) (B : Finset Site) : Prop :=
  ∀ ω ζ : Signs, (∀ x ∈ B, ω.1 x = ζ.1 x ∧ ω.2 x = ζ.2 x) → f ω = f ζ

/-- The covariance of two functions of the signs. -/
def signCov (β : ℝ) (E : Axes N) (η : SpinConfiguration N) (f g : Signs → ℝ) : ℝ :=
  ∫ ω, f ω * g ω ∂signLaw β E η - (∫ ω, f ω ∂signLaw β E η) * ∫ ω, g ω ∂signLaw β E η

/-- Local readings are almost uncorrelated, given the environment, with
everything farther than `r`. The random weight does not depend on `r`,
continuity/scalar-variance/average.md, section 1. -/
def HasSignWeight (β : ℝ) (E : Axes N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ q : ℕ, ∃ K : Site → SpinConfiguration N → ℝ, IsWeight E ν K ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ᵐ η ∂(shade E ν).toMeasure, ∀ (x : Site) (r : ℕ) (B : Finset Site) (f g : Signs → ℝ),
      ReadsSigns f B → Disjoint B (cell x r) → ReadsSigns g (cell x 1) → (∀ ω, |g ω| ≤ 1) →
        |signCov β E η f g| ≤ C * ((r:ℝ) + 1) ^ (-(q:ℝ)) * K x η * √(∫ ω, f ω ^ 2 ∂signLaw β E η)

/-- The derivative of the interaction in the quadrant angle at `x`. -/
def score (β : ℝ) (E : Axes N) (x : Site) (η : SpinConfiguration N) (ω : Signs) : ℝ :=
  β * ∑ y ∈ adjacent x,
    (amplitude E.p η x * amplitude E.q η y * (sign (ω.2 x) * sign (ω.2 y)) -
      amplitude E.q η x * amplitude E.p η y * (sign (ω.1 x) * sign (ω.1 y)))

/-- The quadrant derivative of the mean of `H` over the signs, for a function
`H` with derivatives `D` under rotations of one spin. -/
def slope (β : ℝ) (E : Axes N) (H : SpinConfiguration N → ℝ) (D : Site → SpinConfiguration N → ℝ)
    (x : Site) (η : SpinConfiguration N) : ℝ :=
  ∫ ω, sign (ω.1 x) * sign (ω.2 x) * D x (paint E ω.1 ω.2 (cover E η)) ∂signLaw β E η +
    signCov β E η (fun ω => H (paint E ω.1 ω.2 (cover E η))) (score β E x η)

/-- The mean over the signs of a smooth local function has these derivatives,
continuity/plane-stiffness.md, (7). -/
def HasSlope (β : ℝ) (E : Axes N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ (B : Finset Site) (H : SpinConfiguration N → ℝ) (D : Site → SpinConfiguration N → ℝ),
    Continuous H → DependsOn H (B : Set Site) → (∀ x, Continuous (D x)) →
    (∀ x ∉ B, ∀ σ, D x σ = 0) →
    (∀ x σ, HasDerivAt (fun θ => H (swirlAt E x θ σ)) (D x σ) 0) →
      HasGradient E ν (quench β 0 E H) (slope β E H D)

end Sign

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut
end
