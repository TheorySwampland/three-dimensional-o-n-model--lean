module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Halving
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Tensor.Definition
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Volume
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Input

/-! The outputs of the other modules used in the combination,
non-gaussianity/summable/tower.md under quadratic growth of the susceptibility.
The constancy of the second charge between consecutive scales is `Ratio.Steady`,
and the defect of a halving is `Ratio.Drop`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Combine

open Filter MeasureTheory
open QuantumFieldTheory.SpinField.Critical (susceptibility)
open Duration (Window two unit arm)
open Ratio (relative IsSource defect wave)
open scoped Topology

variable {N : ℕ+}

/-- The susceptibility grows quadratically. This is the hypothesis to be refuted. -/
def Quadratic (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n → c * (n : ℝ) ^ 2 ≤ susceptibility ν n

/-- The normalized amplitude of the second charge is almost decreasing,
summable/vanish.md (2). -/
def Late (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ a : ℕ in atTop, ∀ b, a ≤ b → relative i j ν b ≤ (1 + ε) * relative i j ν a

/-- The defect and the square of the two-point function of an interval of scales are
paid by a summable cost with one logarithm, summable/triangle.md (1). -/
def Interval (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∃ μ : ℕ → ℝ, (∀ l, 0 ≤ μ l) ∧ Summable μ ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ a : ℕ in atTop,
    ∀ (p : Window) (b : ℕ), IsSource p (2 ^ a / 1000) → a ≤ b →
      defect i j ν p (wave b - wave a) (wave b - wave a) + two i j ν p (wave b - wave a) ^ 2 ≤
        C * Real.log (2 + (b - a : ℕ)) *
          (∑ l ∈ Finset.Ico a b, μ l + ((1 + (b - a : ℕ) : ℝ) ^ 2)⁻¹)

/-- The deficits of the boxes are summable over the dyadic scales,
summable/window.md (1). -/
def Volume (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  Summable (Fourth.deficit i j ν)

/-- The contact of four charges is paid by the deficit of the window,
summable/contact.md (1). -/
def Touch (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ (M : ℕ) (c : ℝ), 0 < c → ∃ K : ℝ, 0 ≤ K ∧ ∀ R : ℕ, 2 ≤ R → ∀ f : Site → ℝ,
    Contact.IsWindow M R f → ∀ B : Finset Site, (∀ x ∈ B, c / √R ^ 5 ≤ f x) →
      (Contact.touch ν.toMeasure i j (box (M * R)) f B / R) ^ 2 ≤
        K * √(1 + Real.log R) * Contact.deficit ν.toMeasure i j (box (M * R)) f

/-- The normalized outer windows `𝓗` of reconnect/backward.md at the radius `R`. -/
structure IsShell (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (a b C : ℝ)
    (R : ℕ) (h : Window) : Prop where
  nonneg : 0 ≤ h
  support : ∀ x, h x ≠ 0 → a ≤ ‖Tensor.point R x‖ ∧ ‖Tensor.point R x‖ ≤ b
  unit : two i j ν (unit 0) h = 1
  height : ∀ x, h x ≤ C / ((R : ℝ) ^ 3 * axial i j ν R)

/-- The smallest fourth arm mass `⟨z 0 ^ 4 conj (z h) ^ 4⟩ / 4!` of the outer windows at
the scale `2 ^ n`. -/
def floor (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (a b C : ℝ) (n : ℕ) : ℝ :=
  sInf ((fun h => arm i j ν h 4) '' {h | IsShell i j ν a b C (2 ^ n) h})

/-- One comparison of the fourth arm masses at two distant scales with almost equal
second charges, reconnect/backward.md (2) and (3). -/
def Backward (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (a b C : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ M n₀ : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ m ≥ n₀, ∀ n ≥ m + M,
    |relative i j ν n / relative i j ν m - 1| ≤ δ → floor i j ν a b C m ≤ K * floor i j ν a b C n

/-- The outputs of sections 五 to 十 of decay-vanish.md for one state. -/
structure Output (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop where
  steady : Ratio.Steady i j ν
  late : Late i j ν
  drop : Ratio.Drop i j ν
  interval : Interval i j ν
  volume : Volume i j ν
  touch : Touch i j ν
  backward : ∃ a b C₀ : ℝ, 0 < a ∧ a < b ∧ ∀ C, C₀ ≤ C → Backward i j ν a b C

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Combine
end
