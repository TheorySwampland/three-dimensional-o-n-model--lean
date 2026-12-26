module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Spot.Range
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Disc.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Push.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Integrate.Definition

/-! Lift a single position after rotation and undo the angle. Only a replaced position is lifted on the fresh sample. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Spot

open Finset MeasureTheory PhaseDiagram LeeYang
open Four.Stream
open Leaf (Side corner)
open scoped ENNReal ComplexConjugate

variable {N : ℕ+} {V E : Type} {m : ℕ} {Δ C R b s h δ y θ : ℝ}
variable (G : Graph N V E)

variable [DecidableEq V] [DecidableEq E]

def single {I X : Type} [DecidableEq I] (i : I) (f : X → X) (x : I → X) (j : I) :=
  if j = i then f (x j) else x j

def row (e : E) (f : (Bool → ℂ) → Bool → ℂ) (x : Center E → ℂ) (l : Center E) :=
  single e f (fun j p => x (j,p)) l.1 l.2

def move (C δ θ : ℝ) (neg : Bool) : Site V E → Base N V E → Base N V E
  | .inl i => Prod.map (single i (Push.undo G.axes θ δ neg)) id
  | .inr e => Prod.map id (row e (Disc.lift C δ θ neg))

def revise (C δ θ : ℝ) (neg : Bool) (j : Site V E) : World N V E m → World N V E m :=
  Prod.map (move G C δ θ neg j) id

def couple (C δ θ : ℝ) (neg : Bool) (j : Site V E) (I : Finset E) :
    Integrate.Pair N V E m → Integrate.Pair N V E m :=
  if patch G I j then Prod.map id (revise G C δ θ neg j)
  else Prod.map (revise G C δ θ neg j) id

def price (N : ℕ+) (β : ℝ) := (2:ℝ)^(N:ℕ) + Disc.cost β

theorem price_pos (N : ℕ+) (β : ℝ) : 0 < price N β :=
  add_pos (by positivity) (Disc.cost_pos _)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Spot
end
