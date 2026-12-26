module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Interface.Fine

/-! The frequency estimates used at the terminal orders. We use the fixed-position
moment before the sum over positions in slow/cap.md (3), and the one-slot
thin-layer estimate in slow/fold.md (7). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal

open MeasureTheory Finset

variable {N : ℕ+}

/-- The square sum of the individual moment norms. -/
def pointNorm (ν : ProbabilityMeasure (SpinConfiguration N)) (q : ℕ) {r : ℕ}
    (S : Fin r → Finset Site) (T : (Fin r → Site) → SpinConfiguration N → ℝ) : ℝ :=
  Real.sqrt (∑ y ∈ Fintype.piFinset S,
    ((∫ σ, |T y σ| ^ q ∂ν.toMeasure) ^ (1/(q:ℝ))) ^ 2)

/-- Full box. The subset of high frequency slots can be empty. -/
def FinePoint (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∃ c > (0:ℝ), ∃ k₀ : ℕ, ∃ η₁ > 0, ∀ η : ℝ, 0 < η → η ≤ η₁ → ∀ C₀ b : ℝ, ∀ k ≥ k₀, ∀ q : ℕ, 2 ≤ q →
    ∃ B : ℝ, ∃ C ≥ (1:ℝ), Late i j ν η C₀ fun R => ∀ g : ℕ, 1 ≤ g → g ≤ R → ∀ (p : ℤ) (o : Site),
      ∀ r ≥ 1, ∀ (D : Finset (Fin r)) (d : Fin r → ℕ) (H : Fin r → Site → Site → ℝ),
        (∀ a ∈ D, High o (d a) k b (H a) ∧ 8 * d a ≤ g) →
          (∀ a ∉ D, d a = 1 ∧ H a = fun x y => if x = y then 1 else 0) →
            pointNorm ν q (fun _ => front₀ p g R R) (fun y σ => rows (fun _ => o) d H
              (fun x => appellPast i j ν R p x σ) y) ≤
                (C * r * (R/g:ℝ))^(B*r) * ∏ a ∈ D, ((d a:ℝ)/R)^c

/-- On one layer only a single high frequency slot is needed. Its side is
smaller than the depth by a power of the depth ratio. -/
def FineLayer (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∃ c > (0:ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ k₀ : ℕ, ∃ η₁ > 0,
    ∀ η : ℝ, 0 < η → η ≤ η₁ → ∀ C₀ b : ℝ, ∀ k ≥ k₀, ∀ q : ℕ, 2 ≤ q →
    ∃ C ≥ (1:ℝ), ∃ N₀ : ℕ, Late i j ν η C₀ fun R => ∀ w : ℕ, 1 ≤ w → w ≤ R → N₀ * w ≤ R →
      ∀ (p : ℤ) (o : Site) (d : ℕ) (H : Site → Site → ℝ),
        High o d k b H → 8 * d ≤ w → (d:ℝ) ≤ w * (R/w:ℝ)^(-ε) →
          squareNorm ν q (fun _ : Fin 1 => front₀ p w (2*w) R)
            (fun y σ => rows (fun _ => o) (fun _ => d) (fun _ => H)
              (fun x => appellPast i j ν R p x σ) y) ≤
                C * (R/w:ℝ)^(2*η) * ((d:ℝ)/w)^c

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal
end
