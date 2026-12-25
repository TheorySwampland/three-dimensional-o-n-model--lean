module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Statement

/-! The elementary facts of research/critical-state/work/moderate.md, section 一, which
enter the variance estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Variance

open LeeYang PhaseDiagram

variable {N : ℕ+} {a b : Fin N}

/-- The magnetization is at least a multiple of the field. -/
def LevelBound (β : ℝ) (a b : Fin N) : Prop := ∃ m : ℝ, 0 < m ∧
  ∀ (k : ℕ) (s h : ℝ), 0 ≤ s → s ≤ 1 → 0 < h → h ≤ 1 → m * h ≤ level β a b k s h

/-- The prediction of a pendant which has not been read is nearly proportional to the
prediction of its lattice spin. -/
def PendantBound (hab : a ≠ b) (β : ℝ) (j : Fin N) : Prop := ∃ q K : ℝ, 0 < q ∧ 0 < K ∧
  ∀ (k : ℕ) (s h : ℝ), 0 ≤ s → s ≤ 1 → 0 < h → h ≤ 1 →
    ∀ (S : Finset (Vertex (DyadicTorus k))) (x : DyadicTorus k), .inr x ∉ S →
      ∀ σ : Vertex (DyadicTorus k) → Spin N,
        |look hab (dyadicAction β a b k s h) (coordinate (.inr x) j) S σ -
          q * look hab (dyadicAction β a b k s h) (coordinate (.inl x) j) S σ| ≤ K * (h + s)

/-- The planar defect of a pendant, corrected by the squared prediction. -/
def defect (hab : a ≠ b) (β : ℝ) (c : Fin N) (k : ℕ) (s h : ℝ)
    (S : Finset (Vertex (DyadicTorus k))) (x : DyadicTorus k)
    (σ : Vertex (DyadicTorus k) → Spin N) : ℝ :=
  look hab (dyadicAction β a b k s h)
      (fun η => (η (.inr x)).val b ^ 2 - (η (.inr x)).val c ^ 2) S σ +
    2 * look hab (dyadicAction β a b k s h) (coordinate (.inr x) c) S σ ^ 2

/-- The predicted product is controlled by the planar defect. -/
def DefectBound (hab : a ≠ b) (β : ℝ) (c : Fin N) : Prop :=
  ∀ (k : ℕ) (s h : ℝ), 0 ≤ s → s ≤ 1 → 0 < h → h ≤ 1 →
    ∀ (S : Finset (Vertex (DyadicTorus k))) (x : DyadicTorus k), .inr x ∉ S →
      ∀ σ : Vertex (DyadicTorus k) → Spin N,
        0 ≤ look hab (dyadicAction β a b k s h) (coordinate (.inr x) a) S σ ∧
        0 ≤ defect hab β c k s h S x σ ∧
        look hab (dyadicAction β a b k s h)
            (fun η => coordinate (.inr x) a η * coordinate (.inr x) c η) S σ ^ 2 ≤
          2 * look hab (dyadicAction β a b k s h) (coordinate (.inr x) a) S σ ^ 2 *
            defect hab β c k s h S x σ

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Variance
end
