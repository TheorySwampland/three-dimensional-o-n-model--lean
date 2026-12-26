module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Spot.Level
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Crossing.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Annulus.Definition

/-! Two local tests for the annular comparison. Only unnormalized restrictions to the two radial bands are compared. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Spot

open Finset MeasureTheory PhaseDiagram LeeYang
open Four.Stream
open Leaf (Side corner)
open scoped ENNReal ComplexConjugate

variable {N : ℕ+} {V E : Type} {m : ℕ} {Δ C R b s h δ y θ : ℝ}
variable (G : Graph N V E)

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

def tail (u : E → ℝ) (s B : ℝ) (j : Site V E) (x : Snapshot N V E) :=
  Crossing.tail G.u G.v (fun i => G.amp x.1 true i * G.T x.1 s x.2 true i)
    (fun i => G.T x.1 s x.2 true i / s) u (ends G j) B

def Compares (u : E → ℝ) (s B C A : ℝ) (ν : Measure (Snapshot N V E)) : Prop :=
  ∀ j : Site V E,
    Annulus.Compare ν (fun x => level G C j x.1) (fun _ => 1) (fun _ => 1) (size C) A ∧
    Annulus.Compare ν (fun x => level G C j x.1)
      (tail G u s B j) (tail G u s (B/4) j) (size C) A

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Spot
end
