module

public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Statement
public import ONModel3D.StatisticalMechanics.Stiffness.Decouple.Statement
public import ONModel3D.StatisticalMechanics.Stiffness.Strip.Statement
public import ONModel3D.StatisticalMechanics.Stiffness.Joint.Residual
public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Reading

/-! The pairing of the balanced potential with the quadrant derivatives of a
rough prediction, continuity/scalar-variance/slice.md (1) and
continuity/stiffness.md, section 3, for any number of components.

The plane is spanned by `X` and `Y`, and `Y` is orthogonal to the magnetization.
The two colours are the axes at the angles of 45 degrees to `X`. The reading
`flow` is the scaled current of the rotation in this plane with its spin part
removed, and `plane` is its prediction by the spins of the plane `x 0 = 0`.

This file collects the statements which enter the pairing. The plane prediction
enters through its slope along a macroscopic wave, which tends to the constant `ℓ b`,
continuity/orbit-score.md (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Pair

open Filter MeasureTheory
open Color
open QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Compact (Within bulk sample)
open Cut (extent inset natScale rough IsWindow IsMixture IsWeight IsBudget)
open Decouple (Budget HasRotation shared twirl)
open Joint (jointField spinField residual)
open Mark (Axes)
open Markov (given level)
open QuantumFieldTheory.SpinField.Critical (RealTest)
open QuantumFieldTheory.SpinField.OrderedPhase (newtonPair)
open QuantumFieldTheory.SpinField.OrderedPhase.Wick (testMul)
open scoped InnerProductSpace Topology

variable {N : ℕ+} (β : ℝ) (E : Axes N) (ν : ProbabilityMeasure (SpinConfiguration N))

section Field

/-- The axes at the angles of 45 degrees to `X` in the plane of `X` and `Y`. -/
structure IsFrame (X Y : Spin N) : Prop where
  first : E.p = (Real.sqrt 2)⁻¹ • (X.val - Y.val)
  second : E.q = (Real.sqrt 2)⁻¹ • (X.val + Y.val)

/-- The magnetic window at the scale R. -/
def window (Y : Spin N) (g : RealTest) (R : ℕ) (σ : SpinConfiguration N) : ℝ :=
  spinField (magnetization ν) Y.val (natScale R) g σ

/-- The current of the rotation, tested by u, without its spin part. -/
def flow (X Y : Spin N) (A : ℝ) (u : Fin 3 → RealTest) (R : ℕ) (σ : SpinConfiguration N) : ℝ :=
  jointField β (planeRotation X Y) (magnetization ν) Y.val (natScale R)
    (residual (⟪X.val, magnetization ν⟫_ℝ / A) u) σ

/-- The prediction of a reading by the spins of the plane `x 0 = 0`. -/
def plane (F : SpinConfiguration N → ℝ) : SpinConfiguration N → ℝ := given ν (level 0 0) F

/-- Rotate every spin by the angle `t b(x/R) / √R`. -/
def wave (b : RealTest) (R : ℕ) (t : ℝ) (σ : SpinConfiguration N) : SpinConfiguration N :=
  fun x => swirl E (t * (sample R b x / (R:ℝ) ^ (1/2 : ℝ))) (σ x)

end Field

section Input

/-- Along a macroscopic wave with the profile b the plane prediction has a slope
which converges to the constant `ℓ b` in the mean square,
continuity/orbit-score.md (1). The turns carry a half energy H for the plane. -/
def Rigid (F : ℕ → SpinConfiguration N → ℝ) (ℓ : RealTest → ℝ) : Prop :=
  ∀ b : RealTest, HasCompactSupport (⇑b) → ∃ (T : ℕ → Orbit.Turn (SpinConfiguration N))
    (H X Y W U D D' : ℕ → SpinConfiguration N → ℝ) (C K : ℝ) (M : ℝ → ℝ),
      (∀ R t σ, (T R).move t σ = wave E b R t σ) ∧
      (∀ᶠ R in atTop,
        Orbit.IsTurn (CenterPlane.observed N (level 0 0)) ν.toMeasure (T R) (H R) (X R) (Y R) (W R) (U R) C K M ∧
        Orbit.IsReading (CenterPlane.observed N (level 0 0)) ν.toMeasure (T R) (H R) (F R) (D R) (D' R) K) ∧
      Tendsto (fun R => ∫ σ, |Orbit.condSlope (CenterPlane.observed N (level 0 0)) ν.toMeasure (X R) (F R) (D R) σ -
        ℓ b| ^ 2 ∂ν.toMeasure) atTop (𝓝 0)

/-- The plane prediction and the magnetic window are orthogonal in the limit. -/
def Orthogonal (Y : Spin N) (F : ℕ → SpinConfiguration N → ℝ) : Prop :=
  ∀ g : RealTest, HasCompactSupport (⇑g) →
    Tendsto (fun R : ℕ => ∫ σ, plane ν (F R) σ * window ν Y g R σ ∂ν.toMeasure) atTop (𝓝 0)

/-- The derivatives of the rough predictions under the rotation of single spins
and their conditional covariances with the products of neighbouring spins,
continuity/scalar-variance/slice.md (4) and continuity/plane-stiffness.md (8). -/
structure IsActual (p : ℝ) (H : ℕ → SpinConfiguration N → ℝ)
    (V : ℕ → Site → SpinConfiguration N → ℝ) : Prop where
  rotation : ∀ᶠ R in atTop, HasRotation E (H R) (V R)
  actual : Budget ν p 0 V
  shared : ∀ θ : ℝ, 0 < θ → ∀ i : Fin 3,
    Budget ν p θ fun R x => shared β E (H R) (twirl E x (x + Pi.single i 1))

/-- One family of rough cuts serves all windows, with both kinds of derivatives.
Each single set of the family predicts almost as well as the plane. -/
def HasCut : Prop :=
  ∃ (w : ℝ → ℕ → Finset Site → ℝ) (K : Site → SpinConfiguration N → ℝ),
    (∀ ε ∈ Set.Ioo (0:ℝ) (1/4), ∀ᶠ R in atTop,
      IsMixture (extent R) (inset ε R) (w ε R)) ∧ IsWeight E ν K ∧
    ∀ F, IsWindow ν F → ∃ C : ℝ, ∀ ε ∈ Set.Ioo (0:ℝ) (1/4),
      (∃ D, IsBudget β E ν K (w ε) ε C F D) ∧
        (∀ᶠ R in atTop, ∀ S, w ε R S ≠ 0 →
          ∫ σ, (Cut.predict β ν S (F R) σ - plane ν (F R) σ) ^ 2 ∂ν.toMeasure ≤ C * ε) ∧
        ∃ V, IsActual β E ν (3/2) (fun R => rough β ν (extent R) (w ε R) (F R)) V

/-- All statements on the environment which enter the pairing. The number A is
the transverse amplitude of the spin. -/
structure Inputs (A : ℝ) : Prop where
  aligned : IsAligned E ν
  disintegrates : Disintegrates β 0 E ν
  moments : Compact.Moments β E ν
  range : Compact.ShortRange β E ν
  rank : Compact.FiniteRank β E ν
  ergodic : Compact.ErgodicReplacement β E ν
  mean : Compact.MeanLimit β E ν A
  sensitive : Decouple.Sensitivity β E ν
  physical : Decouple.Physical β E ν
  cut : HasCut β E ν
  balance : ∀ L : ℕ, ∃ n c d₀, Strip.HasBalance β E ν n c d₀ L

end Input

section Output

/-- A linear functional of the angle, bounded by the supremum of the angle on a cube. -/
def IsTrace (ℓ : RealTest →ₗ[ℝ] ℝ) : Prop :=
  ∀ M : ℕ, ∃ C : ℝ, ∀ (b : RealTest) (B : ℝ), Within M b → (∀ x, |b x| ≤ B) → |ℓ b| ≤ C * B

/-- The pairing near the plane, continuity/scalar-variance/slice.md (1). The sum
is restricted to a fixed macroscopic cube by the cutoff χ, and `b` is the Newton
potential of the source. For the first colour the mean potential of the source is
`A / ⟪E.p, m⟫` times `b`. -/
def LocalPairing (A : ℝ) (H : ℝ → ℕ → SpinConfiguration N → ℝ) (ℓ : RealTest →ₗ[ℝ] ℝ) : Prop :=
  ∀ (L M : ℕ) (g χ b : RealTest), Within L g → (∀ x, |g x| ≤ 1) → Within M χ →
    (∀ f : RealTest, HasCompactSupport (⇑f) → newtonPair f g = ∫ x, f x * b x) →
    ∀ D : ℝ → ℕ → Site → SpinConfiguration N → ℝ,
      (∀ ε ∈ Set.Ioo (0:ℝ) (1/4), ∀ᶠ R in atTop, HasGradient E ν (quench β 0 E (H ε R)) (D ε R)) →
      ∀ η : ℝ, 0 < η → ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ᶠ R : ℕ in atTop,
        |(∑ x ∈ box (M * R), sample R χ x * ∫ σ, Walk.speed β E x σ *
          bulk β E R (box (L * R)) (sample R g) x σ * D ε R x (cover E σ) ∂ν.toMeasure) /
            (R:ℝ) ^ (1/2 : ℝ) - A / ⟪E.p, magnetization ν⟫_ℝ * ℓ (testMul χ b)| ≤ η

end Output

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Pair
end
