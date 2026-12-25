module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Colour.Input
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle.State

/-! The input of the density bound: words of labels at single sites with at most two double
labels. The colour vectors are `e i + I f` with a real vector `f` orthogonal to `e i` of
length at most one, and the double labels are the squares of labels with `f` of length one.
Windows are not enough, because the coefficient inequality holds site by site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle

open Filter MeasureTheory
open scoped Topology
open Tensor (corner)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)

variable {N : ℕ+}

/-- The mean of labels at the sites `s`, those in `D` being double, in the units of
`Chain.Paint.unit`. -/
def word (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ) {n : ℕ}
    (f : Fin n → Fin N → ℝ) (x : Fin n → Site) (s D : Finset (Fin n)) : ℝ :=
  (read ν (fun k => null i (f k)) x s D).re /
    ((√(axial i j ν R) / √2) ^ (s \ D).card * double i j ν R ^ D.card)

/-- The contractions of the label `k` with the other labels. A double label contracted once
is a label at its place. -/
def pulled (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ) {n : ℕ}
    (f : Fin n → Fin N → ℝ) (p : Fin n → Space) (x : Fin n → Site) (s D : Finset (Fin n))
    (k : Fin n) : ℝ :=
  ∑ l ∈ (s \ D).erase k, skew i (f k) (f l) * ‖p k - p l‖⁻¹ *
      word i j ν R f x ((s.erase k).erase l) D +
    Chain.coefficient i j ν R * ∑ l ∈ D, skew i (f k) (f l) * ‖p k - p l‖⁻¹ *
      word i j ν R f x (s.erase k) (D.erase l)

/-- Every coordinate separates the points. -/
def Apart {n : ℕ} (p : Fin n → Space) : Prop := ∀ k l, k ≠ l → ∀ a, p k a ≠ p l a

/-- Tables of sites whose coordinates are separated by `κ * R`. -/
def Loose (κ Λ : ℝ) (R : ℕ) {n : ℕ} (x : Fin n → Site) : Prop :=
  (∀ k, ‖x k‖ ≤ Λ * R) ∧ ∀ k l, k ≠ l → ∀ a, κ * R ≤ |(x k a : ℝ) - x l a|

/-- The words with at most two double labels at single sites. `pull` is the contraction rule
`Chain.Colour` at points in general position, and `floor` is a lower bound for ordinary labels
only which is uniform in the positions. -/
structure Low (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop where
  pull : ∀ (n : ℕ) (f : Fin n → Fin N → ℝ) (p : Fin n → Space) (s D : Finset (Fin n)) (k : Fin n),
    (∀ l, ∑ a ∈ Finset.univ.erase i, f l a ^ 2 ≤ 1) →
    (∀ l ∈ D, ∑ a ∈ Finset.univ.erase i, f l a ^ 2 = 1) → Apart p → D ⊆ s → D.card ≤ 2 → k ∈ s \ D →
      Tendsto (fun R => word i j ν R f (fun l => corner R (p l)) s D -
        pulled i j ν R f p (fun l => corner R (p l)) s D k) atTop (𝓝 0)
  floor : ∀ (n : ℕ) (f : Fin n → Fin N → ℝ) (κ Λ : ℝ), Even n → 0 < κ →
    (∀ l, ∑ a ∈ Finset.univ.erase i, f l a ^ 2 ≤ 1) → (∀ k l, k ≠ l → 0 < skew i (f k) (f l)) →
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ R : ℕ in atTop, ∀ x : Fin n → Site, Loose κ Λ R x →
        c ≤ word i j ν R f x Finset.univ ∅

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle
end
