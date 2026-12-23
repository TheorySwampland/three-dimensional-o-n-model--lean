module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Flow.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice.Vertex

/-! The one mark formula between two leg windows, in the free state and in the radii of an arrival state. In the free state one mark is read. In an arrival state one mark or two marks are read, and every order of the marks appears once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full

open MeasureTheory Filter
open Bridge Threshold State Long.Cone.Flow
open Bridge.Chain.Lattice (vertex)
open Height.Wave (Space)
open scoped Topology

/-- The chain through the marks between two leg windows. One factor α belongs to one ordinary leg. -/
def joined (U : Space → ℝ) (α : ℝ) (L : List (Space → ℝ)) (a b : Space → ℝ) : ℝ :=
  α⁻¹ * (L.permutations.map fun m => ∫ x, a x * tail U m b x).sum

/-- A joint reading of clocks between two leg windows, in the radii of the arrival state. -/
def between (S : Arrival) (ν : ProbabilityMeasure (SpinConfiguration 2)) (v : ℕ)
    (L : List (Space → ℝ)) (a b : Space → ℝ) : ℝ :=
  ∑ x, ∑ y, a (place v S.o x.val) * b (place v S.o y.val) *
    ∫ t, clocks S ν v L (t 0) ∂Marked.law S.graph S.q x y

/-- One mark on the bridges between two leg windows in the free state. -/
def crossing (ν : ProbabilityMeasure (SpinConfiguration 2)) (v : ℕ) (φ a b : Space → ℝ) : ℝ :=
  ∑ z ∈ box (8*2^v), ∑ x ∈ box (8*2^v), ∑ y ∈ box (8*2^v),
    φ (place v 0 z) * (a (place v 0 x) * b (place v 0 y) * (vertex ν x y z / 2))

/-- The one mark formula of the free state, with the units of the readings. -/
def Free (ν : ProbabilityMeasure (SpinConfiguration 2)) (v : ℕ → ℕ) (𝒰 : Filter ℕ)
    (U : Space → ℝ) (α : ℝ) : Prop :=
  ∀ φ a b : Space → ℝ, Window φ 8 → Window a 8 → Window b 8 →
    Tendsto (fun i => crossing ν (v i) φ a b / (((2:ℝ)^(v i))^9 *
      (axial ν (2^(v i)) * Qualification.amplitude ν (2^(v i))))) 𝒰 (𝓝 (joined U α [φ] a b))

/-- The formula for one and for two marks near the centre of the arrival states. -/
def Inner (ν : ProbabilityMeasure (SpinConfiguration 2)) (v : ℕ → ℕ) (𝒰 : Filter ℕ)
    (S : ℕ → Arrival) (U : Space → ℝ) (α : ℝ) : Prop :=
  ∀ (L : List (Space → ℝ)) (a b : Space → ℝ), L ≠ [] → L.length ≤ 2 →
    (∀ φ ∈ L, Window φ 8) → Window a 8 → Window b 8 →
      Tendsto (fun i => between (S i) ν (v i) L a b / (((2:ℝ)^(v i))^6 * axial ν (2^(v i)))) 𝒰
        (𝓝 (joined U α L a b))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full
end
