module

public import ONModel3D.QuantumFieldTheory.Infrastructure.Foundation.Euclidean
public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-! Position differences and derivatives of mixed correlation functions.
The list specifies both the insertion and its coordinate at every step. -/

@[expose] public section
noncomputable section
namespace QFTInfra.Foundation

/-- Integer coordinates on a cubic lattice in spacetime dimension d + 1. -/
abbrev LatticePoint (d : ℕ) : Type := Fin (d + 1) → ℤ

/-- Coordinate derivatives acting on the centers of the insertions. -/
def partialDerivatives {d n : ℕ} (I : List (Fin n × Fin (d + 1))) (F : Config d n → ℝ) :
    Config d n → ℝ :=
  I.foldr (fun p g x => fderiv ℝ g x (Pi.single p.1 (Pi.single p.2 1))) F

/-- Iterated forward differences divided by the physical spacing at
each step. An empty list evaluates the original observable. -/
def forwardDifferences {d n : ℕ} (a : ℝ) (I : List (Fin n × Fin (d + 1)))
    (F : (Fin n → LatticePoint d) → ℝ) : (Fin n → LatticePoint d) → ℝ :=
  I.foldr (fun p g x => (g (x + Pi.single p.1 (Pi.single p.2 1)) - g x) / a) F

end QFTInfra.Foundation
end
