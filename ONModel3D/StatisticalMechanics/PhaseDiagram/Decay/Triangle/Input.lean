module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Seam.Definition
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Star

/-! The statements that make up the single step of non-gaussianity/arrival/side.md, (5).
`Smooth` is the smoothing of a lattice point in plateau/border.md, `SpreadHalf` is
plateau/spread.md (2) for observables of a half space, `Mixed` is plateau/spread.md (1),
`Sided` is arrival/side.md (1) and `PairSeam` the seam of plateau/seamfield.md for
words of net charge two. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle

open MeasureTheory
open Duration (Window)
open Infrared (scalarLaplace)
open Radial (rad)
open Ratio (IsSource echo defect step)
open Ratio.Trace (IsSeamPair height leg reflected spread)

variable {N : ℕ+}

/-- The cost of one step at the scale `2 ^ l`: the energy of the inserted Laplacian at a
slightly smaller scale and the deficit of a slightly larger box. -/
def cost (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (s l : ℕ) : ℝ :=
  Radial.excess (charge i j 1 ν) (l - s) + Fourth.deficit i j ν (l + s)

/-- A point is a bounded window of size `r` up to the Laplacian of a small window. -/
def Smooth : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ, 1 ≤ r → ∃ ψ : Window, ψ.support ⊆ box r ∧
    (Finsupp.single 0 1 - scalarLaplace ψ : Window).support ⊆ box r ∧
    ψ.sum (fun _ a => |a|) ≤ C * r ^ 2 ∧
    ∀ x, |(Finsupp.single 0 1 - scalarLaplace ψ : Window) x| ≤ C / r ^ 3

/-- One probability on translations keeps the reflected square of every observable of a
half space up to a constant. The depth is half of the distance `D` of the plane. -/
def SpreadHalf (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ κ : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ D r : ℕ, 1 ≤ r → 8 * r ≤ D → D ≤ κ * r →
    ∃ w : Window, IsSource w r ∧ (∀ x, w x ≤ C / (D : ℝ) ^ 3) ∧
      ∀ (U : SpinConfiguration N → ℂ) (S : Finset Site), Continuous U →
        DependsOn U (S : Set Site) → (∀ x ∈ S, 2 * x 0 ≤ D) →
          echo ν U (.axis 0) (2 * D) ≤ C * echo ν (spread w U) (.axis 0) (2 * D - 1)

/-- The centres of the tiles of the plateau. -/
def shelf (l : ℕ) : Finset Site := (box (2 ^ (l + 3))).filter fun c => c 0 ≤ 2 ^ (l - 6)

/-- The indicator of the box of radius `r` around `c`. -/
def tile (r : ℕ) (c : Site) : Window := (Fourth.cube r).mapDomain (· + c)

/-- A window between zero and one, equal to one on the part of a box of size `2 ^ l` that
is far from the plane `x 0 = 2 ^ (l - 4)`. -/
def plateau (l : ℕ) : Window :=
  ((2 * 2 ^ (l - 8) + 1 : ℝ) ^ 3)⁻¹ • ∑ c ∈ shelf l, tile (2 ^ (l - 8)) c

/-- A source of mass one next to the plateau is a bounded window up to a word of small
reflected square, plateau/spread.md, (1). -/
def Mixed (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∃ (C : ℝ) (s l₀ : ℕ), 0 ≤ C ∧ ∀ (l : ℕ) (p : Window), l₀ ≤ l → IsSource p (2 ^ l / 1000) →
    ∃ U : Window, U.support ⊆ box (2 ^ (l - 7)) ∧ (∀ x, |U x| ≤ C / 8 ^ l) ∧
      reflected i j ν 0 (2 ^ (l - 3) + 1) (leg (p - U) * leg (plateau l))
        (leg (p - U) * leg (plateau l)) ≤ C * 16 ^ l * cost i j ν s l

/-- The defect of a source near the origin in a Laplace window beyond a coordinate plane. -/
def Sided (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ K : ℝ, ∃ (C : ℝ) (s l₀ : ℕ), 0 ≤ C ∧ ∀ (l : ℕ) (p φ : Window), l₀ ≤ l →
    IsSource p (2 ^ l / 1000) → (∀ x ∈ φ.support, 2 ^ l ≤ 4 * x 0 ∧ rad x ≤ 4 * 2 ^ l) →
    (∀ x, |φ x| ≤ K) → (∀ x, |scalarLaplace φ x| ≤ K / 4 ^ l) →
      defect i j ν p (scalarLaplace φ) (scalarLaplace φ) ≤ C * cost i j ν s l

/-- The defect of every source near the origin in one step, arrival/side.md, (5). -/
def OneStep (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∃ (C : ℝ) (s : ℕ), 0 ≤ C ∧ ∀ (l : ℕ) (p : Window), IsSource p (2 ^ l / 1000) →
    defect i j ν p (step l) (step l) ≤ C * cost i j ν s l

/-- The seam at a half-integer plane normal to the first axis. -/
def PairSeam (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ m : ℤ, Odd m → ∃ ω, IsSeamPair i j ν 0 false m ω

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle
end
