module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Input

/-! The seams of plateau/seamfield.md for words of every net charge. A record of
net charge two is a form with at most one positive eigenvalue, equation (2) of that
page. The integral of two records over the seam is the reflected pairing for all
words on one side, equation (1), whatever their charges are. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace

open MvPolynomial Filter MeasureTheory
open Duration (Window)
open scoped Topology

variable {N : ℕ+}

/-- The two signs of a record of net charge two on the sites `S`. -/
structure IsPair (S : Set Site) (A : Table) : Prop where
  nonneg : ∀ f h : Window, 0 ≤ f → 0 ≤ h → ↑f.support ⊆ S → ↑h.support ⊆ S →
    0 ≤ read A (leg f * leg h)
  reverse : ∀ f h : Window, 0 ≤ h → ↑f.support ⊆ S → ↑h.support ⊆ S →
    read A (leg f ^ 2) * read A (leg h ^ 2) ≤ read A (leg f * leg h) ^ 2

/-- The words in the letters on one side of a plane. -/
def Sided (k : Fin 3) (up : Bool) (m : ℤ) (W : Word) : Prop :=
  W ∈ supported ℝ {l : Site × Bool | l.1 ∈ side k up m}

/-- The seams of growing tori along one plane, for all words on one side. -/
structure IsSeamPair (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (k : Fin 3)
    (up : Bool) (m : ℤ) (ω : ℕ → Measure Table) : Prop where
  probability : ∀ L, IsProbabilityMeasure (ω L)
  pair : ∀ r : ℕ, ∀ᶠ L in atTop, ∀ᵐ A ∂ω L, IsPair (side k up m ∩ box r) A
  square : ∀ W, Sided k up m W → ∀ᶠ L in atTop, MemLp (fun A => read A W) 2 (ω L)
  glue : ∀ F G, Sided k up m F → Sided k up m G →
    Tendsto (fun L => ∫ A, read A F * read A G ∂ω L) atTop
      (𝓝 (reflected i j ν k (height up m) F G))

theorem Graded.sided {k : Fin 3} {up : Bool} {m c : ℤ} {W : Word}
    (h : Graded (side k up m) c W) : Sided k up m W := h.support

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace
end
