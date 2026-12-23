module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State.Definition

/-! Joint readings of several fixed time windows and one terminal window at an arrival state. In the limit the first mark carries a measure of its own, every later step is one potential kernel, and the unordered product sums over the orders of the marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Flow

open MeasureTheory Filter
open Bridge Threshold State
open Height.Wave (Space)
open scoped Topology

/-- The part of a chain after its first mark, with one kernel for each step. -/
def tail (U : Space → ℝ) : List (Space → ℝ) → (Space → ℝ) → Space → ℝ
  | [], f, x => ∫ y, U (x-y) * f y
  | φ :: l, f, x => ∫ y, U (x-y) * φ y * tail U l f y

/-- The marks in the given order, the first one read by the measure k. -/
def ordered (U : Space → ℝ) (k : Measure Space) : List (Space → ℝ) → (Space → ℝ) → ℝ
  | [], f => ∫ x, f x ∂k
  | φ :: l, f => ∫ x, φ x * tail U l f x ∂k

/-- The product of several clocks, each with a fixed window. -/
def clocks (S : Arrival) (ν : ProbabilityMeasure (SpinConfiguration 2)) (v : ℕ)
    (l : List (Space → ℝ)) (r : ↥S.box → ℝ) : ℝ :=
  (l.map fun φ => (∑ y, φ (place v S.o y.val) * (S.q y - r y)) /
    (((2:ℝ)^v)^3 * Qualification.amplitude ν (2^v))).prod

/-- The joint reading of the marks and the terminal window, divided by the row mass. -/
def reading (S : Arrival) (ν : ProbabilityMeasure (SpinConfiguration 2)) (v : ℕ)
    (l : List (Space → ℝ)) (f : Space → ℝ) : ℝ :=
  (∑ b, f (place v S.o b.val) * ∫ t, clocks S ν v l (t 0) ∂Marked.law S.graph S.q S.a b) /
    S.row v

/-- The terminal vertex has the limiting law h. -/
def Ended (ν : ProbabilityMeasure (SpinConfiguration 2)) (v : ℕ → ℕ) (𝒰 : Filter ℕ)
    (S : ℕ → Arrival) (h : Measure Space) : Prop :=
  h Set.univ ≤ 1 ∧ ∀ f : Space → ℝ, Window f 8 →
    Tendsto (fun i => reading (S i) ν (v i) [] f) 𝒰 (𝓝 (∫ x, f x ∂h))

/-- All products of clocks follow the potential after a first mark with measure k. -/
def Carried (ν : ProbabilityMeasure (SpinConfiguration 2)) (v : ℕ → ℕ) (𝒰 : Filter ℕ)
    (S : ℕ → Arrival) (U : Space → ℝ) (k : Measure Space) : Prop :=
  IsFiniteMeasure k ∧ ∀ (l : List (Space → ℝ)) (f : Space → ℝ), l ≠ [] →
    (∀ φ ∈ l, Window φ 8) → Window f 8 →
      Tendsto (fun i => reading (S i) ν (v i) l f) 𝒰
        (𝓝 (l.permutations.map fun m => ordered U k m f).sum)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Flow
end
