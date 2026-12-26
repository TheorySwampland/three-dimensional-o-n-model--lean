module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Arrow.Definition

/-! Combine one tilted and one ordinary arrow configuration without
recording their directions or colors in the merged multiplicities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Arrow

open Finset PhaseDiagram
open Five.Angular (Flow atom Z F mass)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {u v : E → V} {J t : E → ℝ}

abbrev Pair (E : Type) := Flow E × Flow E

def merge (z : Pair E) (e : E) : ℕ := total z.1 e + total z.2 e

def delta (z : Pair E) (e : E) : ℝ := (total z.1 e : ℝ) - total z.2 e

def weight (u v : E → V) (J t : E → ℝ) (z : Pair E) : ℝ :=
  atom u v J t z.1 * atom u v J 0 z.2

abbrev Fiber (n : E → ℕ) := {z : Pair E // merge z = n}

def mergedDiff (u v : E → V) (J t : E → ℝ) (n : E → ℕ) (e : E) : ℝ :=
  ∑' z : Fiber n, weight u v J t z.val * delta z.val e

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Arrow
end
