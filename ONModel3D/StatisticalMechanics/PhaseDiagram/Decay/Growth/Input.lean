module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Label

/-! The statements used by twoplane/envelope.md and regular.md (2). The exchange of
labels, large-charge/labelexchange.md (1), (4), (5), is proved in the module
`Product`. The reflected estimates, large-charge/tensorhardy.md (8), (9) and
continuity/prediction.md (6), follow from it in `Growth`. They hold for every
boundary state with constants which depend only on the state, not on the scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth

open MeasureTheory
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius)

variable {N : ℕ+}

/-- Exchange of labels between two tables with a common background. -/
structure Exchange (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop where
  /-- Two positive and two negative labels, (1), the three square roots of (1) being symmetric. -/
  cross : ∀ (P M : Multiset Site) (a b c d : Site),
    √(table i j ν (a ::ₘ b ::ₘ P) (c ::ₘ d ::ₘ M) * table i j ν P M) ≤
      √(table i j ν (a ::ₘ P) (c ::ₘ M) * table i j ν (b ::ₘ P) (d ::ₘ M)) +
      √(table i j ν (a ::ₘ P) (d ::ₘ M) * table i j ν (b ::ₘ P) (c ::ₘ M))
  uncross : ∀ (P M : Multiset Site) (a b c d : Site),
    √(table i j ν (a ::ₘ P) (c ::ₘ M) * table i j ν (b ::ₘ P) (d ::ₘ M)) ≤
      √(table i j ν (a ::ₘ b ::ₘ P) (c ::ₘ d ::ₘ M) * table i j ν P M) +
      √(table i j ν (a ::ₘ P) (d ::ₘ M) * table i j ν (b ::ₘ P) (c ::ₘ M))
  /-- Three positive labels and a negative one, (1). -/
  slide : ∀ (P M : Multiset Site) (a b c d : Site),
    √(table i j ν (a ::ₘ b ::ₘ P) (c ::ₘ M) * table i j ν (d ::ₘ P) M) ≤
      √(table i j ν (a ::ₘ d ::ₘ P) (c ::ₘ M) * table i j ν (b ::ₘ P) M) +
      √(table i j ν (b ::ₘ d ::ₘ P) (c ::ₘ M) * table i j ν (a ::ₘ P) M)
  /-- A given positive label of the first table changes places, (4). -/
  multiple : ∀ n : ℕ, ∃ K : ℝ, ∀ (D E P M P' M' : Multiset Site) (x : Site), x ∈ P →
    D.card + E.card + P.card + M.card + P'.card + M'.card ≤ n →
    table i j ν (D + P) (E + M) * table i j ν (D + P') (E + M') ≤
      K * ((M.map fun y => table i j ν (D + P.erase x) (E + M.erase y) *
          table i j ν (D + x ::ₘ P') (E + y ::ₘ M')).sum +
        (P'.map fun y => table i j ν (D + y ::ₘ P.erase x) (E + M) *
          table i j ν (D + x ::ₘ P'.erase y) (E + M')).sum)
  /-- Two equal labels are taken out together, (5). -/
  pair : ∀ n : ℕ, ∃ K : ℝ, ∀ (P M : Multiset Site) (x : Site), P.card + M.card ≤ n →
    table i j ν (x ::ₘ x ::ₘ P) M ≤
      K * (M.map fun y => ((M.erase y).map fun w =>
        triple i j ν x y w * table i j ν P ((M.erase y).erase w)).sum).sum

/-- The reflected estimates of the axial profile and of one or two double labels. -/
structure Reflected (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop where
  /-- The ordinary axial values drop at a fixed multiple of every radius, the part of
  prediction.md (6) which is used. -/
  drop : ∀ A : ℝ, ∃ m : ℕ, 0 < m ∧ ∀ r : ℕ, 1 ≤ r →
    A * axial i j ν (m * r) ≤ axial i j ν r
  /-- One double label and two ordinary ones, tensorhardy.md (8). -/
  chain : ∀ c : ℝ, ∃ C : ℝ, ∀ r : ℕ, 64 ≤ r → axial i j ν (r / 16) ≤ c * axial i j ν r →
    ∀ x u v : Site, r ≤ radius (u - x) → r ≤ radius (v - x) →
      triple i j ν x u v ≤ C * double i j ν (r / 64) *
        √(axial i j ν (radius (u - x)) * axial i j ν (radius (v - x)))
  /-- Two double labels with their auxiliary labels, tensorhardy.md (9). -/
  mirror : ∀ c : ℝ, ∃ C : ℝ, ∀ r s : ℕ, 64 ≤ r → 64 ≤ s →
    axial i j ν (r / 16) ≤ c * axial i j ν r → axial i j ν (s / 16) ≤ c * axial i j ν s →
    ∀ x y : Site, 64 * r ≤ radius (x - y) → 64 * s ≤ radius (x - y) →
      table i j ν {x, x, y + axis s} {x + axis r, y, y} ≤
        C * (double i j ν (r / 64) * double i j ν (s / 64) *
          √(axial i j ν r * axial i j ν s))

/-- The two groups of inputs, for every boundary state. -/
def Inputs (N : ℕ+) : Prop :=
  ∀ (i j : Fin N) (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration N)), i ≠ j →
    Threshold.BoundaryState β ν → Exchange i j ν ∧ Reflected i j ν

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth
end
