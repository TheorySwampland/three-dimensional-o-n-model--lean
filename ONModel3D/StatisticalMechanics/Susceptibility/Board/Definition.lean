module

public import ONModel3D.StatisticalMechanics.Susceptibility.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Local
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Dyadic

/-! A box carrying angular charge and its conditional transverse correlation, after tile.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Board

open Finset MeasureTheory Filter PhaseDiagram
open FixedCenter.Large
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β h t : ℝ} {k r R : ℕ}

section Graph

variable {V E : Type} (u v : E → V)

/-- A region of the graph where the table is a gradient. -/
structure Patch (α : E → ℝ) (R : ℕ) where
  sites : Finset V
  x : V
  y : V
  hx : x ∈ sites
  hy : y ∈ sites
  height : V → ℝ
  step : ∀ e, u e ∈ sites → v e ∈ sites → height (v e) - height (u e) = α e
  rise : |height y - height x| = (R:ℝ)

variable [DecidableEq V]

def restrict (J : E → ℝ) (W : Finset V) (e : E) : ℝ :=
  if u e ∈ W ∧ v e ∈ W then J e else 0

variable [Fintype V] [Fintype E]

def polar (i j : Fin N) (J : E → ℝ) (x y : V) (σ : V → Spin N) : ℝ :=
  Plane.radius i j (σ x) * Plane.radius i j (σ y) *
    Plane.bracket i j u v J 0 σ (fun z => XY.re (z x / z y))

variable {u v} {α : E → ℝ}

def Patch.read (P : Patch u v α R) (i j : Fin N) (J : E → ℝ) :=
  polar u v i j (restrict u v J P.sites) P.x P.y

end Graph

abbrev Piece (k R : ℕ) :=
  Patch Prod.fst (FixedCenter.Large.target (dyadicProjection k)) uniform R

def value (β : ℝ) (i j : Fin N) (P : Piece k R) :=
  P.read i j (fun _ => β)

def average (β : ℝ) (i j : Fin N) (P : Piece k R) : ℝ :=
  ∫ σ, value β i j P σ ∂(torusLaw N β (dyadicProjection k)).toMeasure

def Inside (P : Piece k R) : Prop :=
  ∀ x ∈ P.sites, ∀ d : Fin 3, (x d).val < 4*R

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Board
end
