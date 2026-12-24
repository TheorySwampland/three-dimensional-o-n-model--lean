module

public import ONModel3D.StatisticalMechanics.Stiffness.Span.Statement
public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Statement

/-! The decay of the energy of the marked potential on shells far outside its
source, continuity/variable.md section 2 and continuity/scalar-variance/shell.md,
for any number of components.

The potential is read at three places: at a site, at the representative of the
site in the retained set, and at the representative of a bond. Averages are
taken over boxes of radius l, and the scale R of the source is at most l. The
constants depend on the state, the threshold and the scale n of the bond
representatives, never on R, l or the source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Shell

open MeasureTheory
open Color
open Mark (Axes)
open Stiffness.Compact (Source bulk)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

variable {N : ℕ+}

section Reading

variable (β : ℝ) (E : Axes N)

/-- The potential at the representative of a site in the retained set. -/
def settled (t : ℝ) (R : ℕ) (Q : Finset Site) (g : Site → ℝ) (x : Site)
    (σ : SpinConfiguration N) : ℝ :=
  bulk β E R Q g (Retain.agent (Retain.obstacle β E t σ σ) x) σ

/-- The potential at the representative of a bond. -/
def posted (n R : ℕ) (Q : Finset Site) (g : Site → ℝ) (e : LatticeBond)
    (σ : SpinConfiguration N) : ℝ :=
  bulk β E R Q g (Span.agent β E n e σ) σ

/-- The conditional mean of the current of the rotation from the first to the
second axis through a bond, the antisymmetric part of the jump rates. -/
def drift (e : LatticeBond) (σ : SpinConfiguration N) : ℝ :=
  β * (height β 0 (amplitude E.p σ) e.1 * height β 0 (amplitude E.q σ) (target e) -
    height β 0 (amplitude E.q σ) e.1 * height β 0 (amplitude E.p σ) (target e))

end Reading

section Claim

variable (β : ℝ) (E : Axes N) (ν : ProbabilityMeasure (SpinConfiguration N)) (n : ℕ) (t : ℝ)

/-- shell.md (8): the average of the height times the potential over a box of
radius l is at most C R / l in every moment. -/
def SmallAverages : Prop :=
  ∀ L₀ q : ℕ, ∃ C : ℝ, ∀ R : ℕ, 1 ≤ R → ∀ Q g, Source L₀ R Q g → ∀ l : ℕ, R ≤ l →
    ∫ σ, |(∑ x ∈ box l, height β 0 (amplitude E.p σ) x * bulk β E R Q g x σ) / (l:ℝ) ^ 3| ^ q
      ∂ν.toMeasure ≤ C * ((R:ℝ) / l) ^ q

/-- variable.md (5): the mean square of the potential at the representatives of
the sites, also with the weight of the site, decays faster than R / l. -/
def SmallSquares : Prop :=
  ∀ L₀ : ℕ, ∃ C : ℝ, ∀ R : ℕ, 1 ≤ R → ∀ Q g, Source L₀ R Q g → ∀ l : ℕ, R ≤ l →
    ∀ F ⊆ box l, ∑ x ∈ F, ∫ σ, Span.cost β E n x σ * settled β E t R Q g x σ ^ 2 ∂ν.toMeasure ≤
      C * (l:ℝ) ^ 3 * ((R:ℝ) / l) ^ (103/100 : ℝ)

/-- variable.md (4): the representatives of a site and of a bond near it carry
nearly the same potential, in the mean square over any box of radius l. -/
def SmallReplacements : Prop :=
  ∀ L₀ : ℕ, ∃ C : ℝ, ∀ R : ℕ, 1 ≤ R → ∀ Q g, Source L₀ R Q g → ∀ l : ℕ, R ≤ l →
    ∀ z, ∀ F ⊆ move z (box l), ∀ b : Site → LatticeBond, (∀ x, b x ∈ Span.near x) →
      ∑ x ∈ F, ∫ σ, (posted β E n R Q g (b x) σ - settled β E t R Q g x σ) ^ 2 ∂ν.toMeasure ≤
        C * (l:ℝ) ^ 3 * ((R:ℝ) / (l:ℝ) ^ 3) ^ (63/100 : ℝ)

/-- variable.md (2): the energy of the potential on the shell between L R and
2 L R. A bond belongs to the shell if one of its ends does. -/
def Decays : Prop :=
  ∀ L₀ : ℕ, ∃ C : ℝ, ∀ R : ℕ, 1 ≤ R → ∀ Q g, Source L₀ R Q g →
    ∀ L : ℝ, 1 ≤ L → L ≤ (R:ℝ) ^ (21/10 : ℝ) → ∀ F : Finset LatticeBond,
      (∀ e ∈ F, ∃ x, (x = e.1 ∨ x = target e) ∧ L * R ≤ dist x 0 ∧ dist x 0 ≤ 2 * L * R) →
        ∑ e ∈ F, ∫ σ, Compact.conductance β E e σ *
          (bulk β E R Q g (target e) σ - bulk β E R Q g e.1 σ) ^ 2 ∂ν.toMeasure ≤
            C * R * L ^ (-(1/100) : ℝ)

/-- The results of variable.md section 2 for the first colour. The second colour
is the same statement for the axes in the opposite order. -/
structure HasShells : Prop where
  average : SmallAverages β E ν
  square : SmallSquares β E ν n t
  replace : SmallReplacements β E ν n t
  decay : Decays β E ν

end Claim

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Shell
end
