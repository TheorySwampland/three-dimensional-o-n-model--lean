module

public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Statement

/-! The insensitivity of macroscopic averages of the marked potential to a
single spin, continuity/sensitivity.md, and the comparison of the quadrant
rotation of a conditional mean with the rotation of the actual spins,
continuity/scalar-variance/physical.md (1), for any number of components.

The change of a reading is measured by a uniform new spin at one site, instead
of a derivative in its angle. The second comparison needs only this change, and
no logarithmic bound for a derivative. All constants are independent of the
scale R, and of the sources inside their class. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Decouple

open Filter MeasureTheory
open Color
open QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Compact (Source sample)
open Mark (Axes)
open Function (update)
open QuantumFieldTheory.SpinField.Critical (RealTest)
open scoped InnerProductSpace Topology

variable {N : ℕ+}

section Reading

variable (β : ℝ) (E : Axes N) (ν : ProbabilityMeasure (SpinConfiguration N))

/-- The marked kernel of the first colour between two macroscopic sources. -/
def pairing (R : ℕ) (P Q : Finset Site) (f g : Site → ℝ) (σ : SpinConfiguration N) : ℝ :=
  (∑ x ∈ P, ∑ y ∈ Q, f x * g y * kernel β 0 (amplitude E.p σ) x y) / (R:ℝ) ^ 5

/-- The mean change of order q of a reading when the spin at x is replaced by a
uniform spin. -/
def change (q : ℝ) (Ψ : SpinConfiguration N → ℝ) (x : Site) : ℝ :=
  ∫ σ, ∫ u, |Ψ (update σ x u) - Ψ σ| ^ q ∂sphereLaw N ∂ν.toMeasure

/-- Readings of the environment at all scales with bounded moments, whose change
in a single spin is small in the average over a macroscopic box. -/
structure IsInsensitive (Ψ : ℕ → SpinConfiguration N → ℝ) : Prop where
  measurable : ∀ R, Measurable (Ψ R)
  environment : ∀ R σ, Ψ R (cover E σ) = Ψ R σ
  bounded : ∀ R, ∃ B : ℝ, ∀ σ, |Ψ R σ| ≤ B
  moment : ∀ q : ℝ, 1 ≤ q → ∃ C : ℝ, ∀ R : ℕ, 1 ≤ R → ∫ σ, |Ψ R σ| ^ q ∂ν.toMeasure ≤ C
  change : ∀ (M : ℕ) (q : ℝ), 1 ≤ q → ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, ∀ R : ℕ, 1 ≤ R →
    (∑ x ∈ box (M * R), change ν q (Ψ R) x) / (R:ℝ) ^ 3 ≤ C * (R:ℝ) ^ (-δ)

/-- The first result, uniform in the sources. -/
def Sensitivity : Prop :=
  ∀ (L M : ℕ) (q : ℝ), 1 ≤ q → ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, ∀ R : ℕ, 1 ≤ R →
    ∀ P Q f g, Source L R P f → Source L R Q g →
      (∑ x ∈ box (M * R), change ν q (pairing β E R P Q f g) x) / (R:ℝ) ^ 3 ≤ C * (R:ℝ) ^ (-δ)

end Reading

section Rotation

variable (β : ℝ) (E : Axes N) (ν : ProbabilityMeasure (SpinConfiguration N))

/-- The oriented product of two spins in the plane of the axes. The current of
the rotation in this plane is β times this product. -/
def twirl (x y : Site) (σ : SpinConfiguration N) : ℝ :=
  ⟪E.p, (σ x).val⟫_ℝ * ⟪E.q, (σ y).val⟫_ℝ - ⟪E.q, (σ x).val⟫_ℝ * ⟪E.p, (σ y).val⟫_ℝ

/-- The conditional covariance of two functions given the environment. -/
def shared (F G : SpinConfiguration N → ℝ) (σ : SpinConfiguration N) : ℝ :=
  quench β 0 E (fun τ => F τ * G τ) σ - quench β 0 E F σ * quench β 0 E G σ

/-- A continuous function with continuous derivatives V x under the rotation of
the spin at x in the plane of the axes. -/
structure HasRotation (H : SpinConfiguration N → ℝ) (V : Site → SpinConfiguration N → ℝ) :
    Prop where
  continuous : Continuous H
  continuous_deriv : ∀ x, Continuous (V x)
  deriv : ∀ x σ, HasDerivAt (fun θ => H (swirlAt E x θ σ)) (V x σ) 0

/-- The average of order p over the box of radius M R is at most C R ^ θ, for a
family of the natural size R ^ (-5/2). -/
def Budget (p θ : ℝ) (F : ℕ → Site → SpinConfiguration N → ℝ) : Prop :=
  ∀ M : ℕ, ∃ C : ℝ, ∀ᶠ R : ℕ in atTop,
    (∀ x ∈ box (M * R), MemLp (F R x) (ENNReal.ofReal p) ν.toMeasure) ∧
      (∑ x ∈ box (M * R), ∫ σ, ((R:ℝ) ^ (5/2 : ℝ) * |F R x σ|) ^ p ∂ν.toMeasure) / (R:ℝ) ^ 3 ≤
        C * (R:ℝ) ^ θ

/-- The macroscopic sum of a family of local terms against a test function. -/
def total (M R : ℕ) (g : RealTest) (F : Site → SpinConfiguration N → ℝ)
    (σ : SpinConfiguration N) : ℝ :=
  (∑ x ∈ box (M * R), sample R g x * F x σ) / (R:ℝ) ^ (1/2 : ℝ)

/-- The data of a prediction H at all scales. V is its rotation derivative and D
is the quadrant derivative of its conditional mean given the environment. The
conditional covariances with the products of neighbouring spins may lose any
small power of the scale. -/
structure IsPrediction (p : ℝ) (H : ℕ → SpinConfiguration N → ℝ)
    (V D : ℕ → Site → SpinConfiguration N → ℝ) : Prop where
  rotation : ∀ᶠ R in atTop, HasRotation E (H R) (V R)
  gradient : ∀ᶠ R in atTop, HasGradient E ν (quench β 0 E (H R)) (D R)
  actual : Budget ν p 0 V
  quadrant : Budget ν p 0 fun R x σ => Walk.speed β E x σ * D R x (cover E σ)
  shared : ∀ θ : ℝ, 0 < θ → ∀ i : Fin 3,
    Budget ν p θ fun R x => shared β E (H R) (twirl E x (x + Pi.single i 1))

/-- The second result, continuity/scalar-variance/physical.md (1): in the pairing
with an insensitive reading the velocity times the quadrant derivative of the
conditional mean may be replaced by the derivative under the actual rotation. -/
def Physical : Prop :=
  ∀ p : ℝ, 1 < p → ∀ (H : ℕ → SpinConfiguration N → ℝ) (V D : ℕ → Site → SpinConfiguration N → ℝ),
    IsPrediction β E ν p H V D → ∀ Ψ, IsInsensitive E ν Ψ → ∀ (M : ℕ) (g : RealTest),
      Compact.Within M g →
        Tendsto (fun R : ℕ =>
          ∫ σ, total M R g (fun x σ => Walk.speed β E x σ * D R x (cover E σ)) σ * Ψ R σ ∂ν.toMeasure -
            ∫ σ, total M R g (V R) σ * Ψ R σ ∂ν.toMeasure) atTop (𝓝 0)

end Rotation

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Decouple
end
