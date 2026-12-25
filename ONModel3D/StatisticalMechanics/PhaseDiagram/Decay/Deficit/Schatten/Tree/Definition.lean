module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Module

/-! Finite probability trees and their conditional means, the discrete form of
the filtrations in positive/dominance.md. The reports of `Deficit/Base/Report` form
such a tree with `same = Same`. Definitions only. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten

open Finset

/-- A finite probability space with a decreasing sequence of partitions. -/
structure Tree (Ω : Type) [Fintype Ω] where
  weight : Ω → ℝ
  pos : ∀ ω, 0 < weight ω
  total : ∑ ω, weight ω = 1
  same : ℕ → Ω → Ω → Prop
  equiv : ∀ s, Equivalence (same s)
  anti : ∀ {s t}, s ≤ t → ∀ {ω ω'}, same t ω ω' → same s ω ω'

namespace Tree

variable {Ω : Type} [Fintype Ω] (T : Tree Ω) {E : Type} [AddCommGroup E] [Module ℝ E]

/-- The mean. -/
def mean (X : Ω → ℝ) : ℝ := ∑ ω, T.weight ω * X ω

open scoped Classical in
/-- The mass of the cell of a point at the time `s`. -/
def mass (s : ℕ) (ω : Ω) : ℝ := ∑ ω' with T.same s ω ω', T.weight ω'

open scoped Classical in
/-- The conditional mean at the time `s`, with values in any vector space. -/
def cond (s : ℕ) (X : Ω → E) (ω : Ω) : E :=
  (T.mass s ω)⁻¹ • ∑ ω' with T.same s ω ω', T.weight ω' • X ω'

/-- A quantity known at the time `s`. -/
def Known {A : Type} (s : ℕ) (X : Ω → A) : Prop := ∀ ω ω', T.same s ω ω' → X ω = X ω'

/-- A martingale. -/
def Martingale (M : ℕ → Ω → E) : Prop := ∀ s, M s = T.cond s (M (s+1))

/-- Every cell keeps the fraction `κ` of the mass of its parent. -/
def Regular (κ : ℝ) : Prop := ∀ s ω, κ * T.mass s ω ≤ T.mass (s+1) ω

/-- The moment norm. -/
def moment (p : ℝ) (X : Ω → ℝ) : ℝ := (T.mean fun ω => |X ω| ^ p) ^ (1/p)

end Tree

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten
end
