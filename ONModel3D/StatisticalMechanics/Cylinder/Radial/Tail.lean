module

public import ONModel3D.StatisticalMechanics.Cylinder.Conditional.Definition
public import ONModel3D.StatisticalMechanics.Cylinder.Sign.Source
import Mathlib.Tactic

/-! Summable conditional sign correlations on the logarithmic field range. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Radial

open MeasureTheory Finset
open scoped InnerProductSpace

open Filter
open Cylinder.Sign (period Space)

def Tail (N : ℕ+) (β : ℝ) (r : ℕ) [NeZero r] : Prop :=
  ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ᶠ L in Shape.widths,
    ∀ H ∈ Set.Icc (C * Real.log L.val) (L.val : ℝ),
    let p := period r L
    let h := H / Fintype.card (Space r L)
    Conditional.Tail (Ghost.law N β p h) (Sign.action β p h) K


end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Radial
end
