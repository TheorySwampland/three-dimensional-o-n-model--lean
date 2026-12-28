module

public import ONModel3D.StatisticalMechanics.Cylinder.Sign.Gap
public import ONModel3D.StatisticalMechanics.Cylinder.Sign.Kernel
public import ONModel3D.StatisticalMechanics.Cylinder.Ghost.Definition
import Mathlib.Tactic

/-! The two block inputs and the uniform resistance conclusion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Sign

open MeasureTheory PhaseDiagram
open FixedCenter.Large
open scoped Topology InnerProductSpace

variable {I T : Type} {N : ℕ+}

open Filter

variable [AddCommGroup I] [Fintype I] [DecidableEq I]

def diagonal (β : ℝ) (p : Site →+ I) (h : ℝ) (n : ℕ) (i : I) (σ : I → Spin N) :=
  ∑ u ∈ Typical.cube n, conduct β p h σ (i + p u) (i + p u)

def gap (β : ℝ) (p : Site →+ I) (h τ : ℝ) (n : ℕ) (i j : I) (σ : I → Spin N) :=
  ∑ u ∈ Typical.cube n, ∑ v ∈ Typical.cube n,
    trial (interaction β p) (fun _ => h) |axis σ| j (fun y =>
      |level (interaction β p) (fun _ => h) (2 * (τ * n)) (i + p u) y -
        level (interaction β p) (fun _ => h) (2 * (τ * n)) (i + p v) y|)

abbrev Space (r : ℕ) (L : ℕ+) := Periodic.T (r * L.val) L

abbrev period (r : ℕ) [NeZero r] (L : ℕ+) : Site →+ Space r L :=
  prismMap (r * L.val) L.val

/-- A positive block density of diagonal conductance, from the open chains. -/
def Anchors (N : ℕ+) (β : ℝ) (r : ℕ) [NeZero r] : Prop :=
  ∃ a c C : ℝ, 0 < a ∧ 0 < c ∧ 0 < C ∧ ∀ᶠ L in Shape.widths,
    ∀ h : ℝ, 0 < h → h * Fintype.card (Space r L) ≤ L.val →
    ∀ n : ℕ, 0 < n → n ≤ c * min (h * Fintype.card (Space r L)) (Real.sqrt L.val) →
    ∀ i, (Ghost.law N β (period r L) h).real
        {σ | diagonal β (period r L) h n i σ < a * (n : ℝ)^3} ≤
      C * Real.exp (-c * n)

/-- Truncated log differences after drawing the field path. -/
def Depletion (N : ℕ+) (β : ℝ) (r : ℕ) [NeZero r] : Prop :=
  ∀ W τ ε P D : ℝ, 0 < W → 0 < τ → 0 < ε → 0 < P → 0 < D →
  ∃ C₀ C : ℝ, 0 < C₀ ∧ 0 < C ∧ ∀ᶠ L in Shape.widths,
    ∀ h : ℝ, 0 < h →
    h * Fintype.card (Space r L) ∈ Set.Icc (C₀ * Real.log L.val) (L.val : ℝ) →
    ∀ n : ℕ, 0 < n → n ≤ D * Real.log L.val →
    ∀ i j, (Ghost.law N β (period r L) h).real
        {σ | Real.exp (-W * n) ≤ field β (period r L) h σ j ∧
          ε * (n : ℝ)^7 < gap β (period r L) h τ n i j σ} ≤
      C * Real.exp (-P * n)

def Uniform (N : ℕ+) (β : ℝ) (r : ℕ) [NeZero r] : Prop :=
  ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ᶠ L in Shape.widths,
    ∀ h : ℝ, 0 < h →
    h * Fintype.card (Space r L) ∈ Set.Icc (C * Real.log L.val) (L.val : ℝ) →
    Radial.Resistance (Ghost.law N β (period r L) h) β h (period r L)
      (field β (period r L) h) (conduct β (period r L) h) K

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Sign
end
