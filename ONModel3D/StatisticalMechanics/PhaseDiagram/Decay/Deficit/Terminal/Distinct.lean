module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Low.Projected
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Low.Cover

/-! The marked projection estimate of slow/translate.md (1). The only table
requiring common high differences is the one shifted by the posterior means. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal

open Finset MeasureTheory Report Deficit.Subspace

variable {N : ℕ+}

/-- The actual rectangles, ordinary slots before the cutoff and exceptional slots
beyond it, always satisfying the gap from the mirror. -/
def portion {J : Type} [DecidableEq J] (D : Finset Site) (A : ℝ) (R r : ℕ)
    (p : ℤ) (T : Finset J) (a : J) : Finset Site :=
  if a ∈ T then outer D A R r p else core D A R r p

/-- The marked form of the shifted zero-field Appell estimate. -/
def Distinct (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (A : ℝ)
    (R r : ℕ) (p : ℤ) (D : Finset Site) (C : ℝ)
    (E F : (SpinConfiguration N → ℝ) → ℝ) : Prop :=
  let Q := signalAt i j ν R
  ∀ k, 1 ≤ k → k ≤ 2*r → ∀ (T : Finset (Fin k)) (X : Fin k → Finset Site),
    (∀ a, X a ⊆ portion D A R r p T a) →
    ∀ (a : Fin k) (t : ℤ) (u : ℝ), 1/R ≤ u → u ≤ 1 → (∀ x ∈ X a, x 0 ∈ levels t u R) →
      rect X (fun x => F (shifted (state ν.toMeasure) Q (fun y => E (Q y)) x)) ≤
        (r:ℝ)^(0.30*k + 0.002*r + C*(T.card+1)) * Real.sqrt u

/-- Given the full-box coarse prediction bound with moment two and the unmarked
projected inequality, cover every marked position simultaneously. -/
def Translation (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ A ≥ (10:ℝ), ∀ B ≥ (1:ℝ), ∀ C ≥ (0:ℝ), ∀ M ≥ (0:ℝ),
    ∃ C' ≥ C, ∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ (R : ℕ) (s w : ℝ) (p : ℤ),
      Region s w A R r p → 1 ≤ unit i j ν R → Full i j ν A R r 2 B →
      ∀ (K b : ℕ) (P : Protocol ↥(slab s w R) K)
        (ζ : Record K → SpinConfiguration N → ℝ),
      Screened P (signal i j _) (past N p) b ζ →
      Outside P (signal i j _) ν.toMeasure ((r:ℝ)^(-M)) fun ξ =>
        ∀ l ≤ b, let E := after P (signal i j _) ν.toMeasure l ξ
                 let F := passing P (signal i j _) ν.toMeasure l ξ ζ
                 Projected i j ν A R r p C E F →
                 Distinct i j ν A R r p (slab s w R) C' E F

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal
end
