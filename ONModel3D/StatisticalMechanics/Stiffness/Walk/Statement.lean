module

public import ONModel3D.StatisticalMechanics.Stiffness.Retain.Statement
public import ONModel3D.StatisticalMechanics.Stiffness.Compact.Statement

/-! The paths which increase one angle at a time, continuity/road.md section 4 at
zero field, and the moments and the energy of the marked potential,
continuity/scalar-variance/potential.md sections 2 to 4 and
continuity/variable.md (1), for any number of components.

A function which solves the equation of the paths near a site is bounded in
mean square at this site by its values on the retained set, its source and an
error with a stretched exponential factor. The constants depend on the state
and on the threshold only. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk

open MeasureTheory
open Color
open Mark (Axes)
open Directional (adjacent)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped Classical InnerProductSpace

variable {N : ℕ+}

section Rate

variable (β : ℝ) (E : Axes N)

/-- The product of the two mean signs. -/
def speed (x : Site) (η : SpinConfiguration N) : ℝ :=
  magnet β 0 (amplitude E.p η) x * magnet β 0 (amplitude E.q η) x

/-- The rate from x to y before the division by the speed at x. -/
def rate (x y : Site) (η : SpinConfiguration N) : ℝ :=
  if y ∈ adjacent x then
    β * (height β 0 (amplitude E.q η) x * height β 0 (amplitude E.p η) y) else 0

/-- Environments with positive coordinates and positive mean signs at all sites. -/
def inner : Set (SpinConfiguration N) :=
  {η | ∀ x, 0 < ⟪E.p, (η x).val⟫_ℝ ∧ 0 < ⟪E.q, (η x).val⟫_ℝ ∧
    0 < magnet β 0 (amplitude E.p η) x ∧ 0 < magnet β 0 (amplitude E.q η) x}

/-- The equation of the paths with source s at the sites of S. The derivative is
the derivative in the angle at the site itself,
continuity/scalar-variance/potential.md (4). -/
def Relaxes (S : Finset Site) (V s : Site → SpinConfiguration N → ℝ) : Prop :=
  ∀ x ∈ S, ∀ η ∈ inner β E, HasDerivAt (fun θ => V x (swirlAt E x θ η))
    ((∑ y ∈ adjacent x, rate β E x y η * (V x η - V y η)) / speed β E x η - s x η) 0

end Rate

section Claim

variable (β : ℝ) (E : Axes N) (ν : ProbabilityMeasure (SpinConfiguration N))

/-- The mean square at a site is paid by the retained set within distance d, by
the source, and by the paths which leave the box of radius d before they reach
the retained set, continuity/strip-tail.md section 4. -/
def Arrives (t : ℝ) : Prop :=
  ∃ C c : ℝ, 0 < c ∧ ∃ k : ℕ, ∀ (x : Site) (d : ℕ), 1 ≤ d →
    ∀ (V s : Site → SpinConfiguration N → ℝ) (B : ℝ), (∀ y, Measurable (V y)) →
      (∀ y, Measurable (s y)) → (∀ y η, |V y η| ≤ B) → (∀ y η, |s y η| ≤ B) →
        Relaxes β E (move x (box d)) V s →
          ∫ η, speed β E x η * V x η ^ 2 ∂(shade E ν).toMeasure ≤
            C * (d:ℝ) ^ k *
              (∑ y ∈ move x (box (d + 1)), ∫ η, (if y ∈ Retain.kept β E t η then V y η ^ 2 else 0)
                  ∂(shade E ν).toMeasure +
                ∑ y ∈ move x (box d), ∫ η, speed β E y η * s y η ^ 2 ∂(shade E ν).toMeasure +
                Real.exp (-(c * (d:ℝ) ^ (1/4 : ℝ))) *
                  Real.sqrt (∑ y ∈ move x (box (d + 1)), ∫ η, V y η ^ 4 ∂(shade E ν).toMeasure))

/-- The energy of the powers of the potential of a nonnegative source,
continuity/scalar-variance/potential.md (2). -/
def PowerEnergy : Prop :=
  ∀ (L : ℕ) (p : ℝ), 2 ≤ p → ∃ C : ℝ, ∀ R : ℕ, 1 ≤ R → ∀ Q g, Compact.Source L R Q g →
    (∀ x, 0 ≤ g x) → ∀ F : Finset LatticeBond,
      ∑ e ∈ F, ∫ σ, Compact.conductance β E e σ *
        (|Compact.bulk β E R Q g (target e) σ| ^ (p / 2) -
          |Compact.bulk β E R Q g e.1 σ| ^ (p / 2)) ^ 2 ∂ν.toMeasure ≤ C * R

/-- The moments and the energy of the marked potential at every scale and for
every source, continuity/variable.md (1), and the estimate for the paths. -/
structure HasPotentialBounds (t : ℝ) : Prop where
  moments : Compact.Moments β E ν
  energy : Compact.Energy β E ν
  power : PowerEnergy β E ν
  arrives : Arrives β E ν t

end Claim

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk
end
