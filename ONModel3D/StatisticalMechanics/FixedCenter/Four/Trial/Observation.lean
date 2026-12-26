module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Trial.Proper

/-! The unbiased estimator is the sum of the target squares and individual centered coin corrections. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Trial

open MeasureTheory Moderate Moderate.Sweep Scan
open scoped Classical

variable {T C : Type} [Fintype T] {R m : ℕ}

variable {V : Test T C R m} {ω : Tape T R} {z : Sample T C}

variable (V : Test T C R m) (ω : Tape T R)

def Test.target (z : Sample T C) := ∑ x, V.Y x z ^ 2

def Test.multiplier (i : Slot T R) : ℝ :=
  (if V.plan.bit ω i then 1 / V.price i else 0) - 1

def Test.delta (i : Slot T R) (z : Sample T C) :=
  V.multiplier ω i * (V.stop ω i).indicator
    (fun z => V.Y (V.plan.site i) z ^ 2 - 2 * V.center ω i z * V.Y (V.plan.site i) z) z

def Test.guess (z : Sample T C) := V.target z + ∑ i, V.delta ω i z

def Test.visible (d : Index T R m) (z : Sample T C) :=
  V.target z + ∑ i, if start i 0 ≤ d then V.delta ω i z else 0

def Test.baseCost (D : Data (Vertex T) C) (x : T) (z : Sample T C) :=
  {z | ¬∃ i, V.place i = .inr x ∧ z ∈ V.stop ω i}.indicator (D.mag (.inr x)) z

def Test.meanCost (D : Data (Vertex T) C) (i : Slot T R) (z : Sample T C) :=
  (V.stop ω i).indicator (fun z => D.mag (V.place i) z * V.center ω i z ^ 2) z

def Test.jumpCost (i : Slot T R) (z : Sample T C) := (V.stop ω i).indicator (V.charge ω i) z

variable [DecidableEq T]

def Test.reserve (D : Data (Vertex T) C) (x : T) (z : Sample T C) :=
  V.baseCost ω D x z + ∑ i, if V.plan.site i = x then V.meanCost ω D i z else 0

def Test.budget (D : Data (Vertex T) C) (h K : ℝ) :=
  4 / h * (∑ x, ∫ z, V.baseCost ω D x z ∂D.law) +
  ∑ i, (8 / h * (∫ z, V.meanCost ω D i z ∂D.law) +
    16 * K / V.price i * (∫ z, V.jumpCost ω i z ∂D.law))

def Test.fee (D : Data (Vertex T) C) (h K : ℝ) :=
  ∑ ω, pathMass V.plan.p ω * V.budget ω D h K
end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Trial
end
