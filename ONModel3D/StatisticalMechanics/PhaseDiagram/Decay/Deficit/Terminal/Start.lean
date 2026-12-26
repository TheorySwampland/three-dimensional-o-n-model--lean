module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Grid
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Interface.Start

/-! Static estimate at a single initial mirror before taking the intersection
of the tests of that order. The lower cutoff of LowSmall is still zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal

open Finset MeasureTheory

variable {N : ℕ+} {S : Finset Site}

/-- The fourth Schatten bound at one mirror, on all admissible positions. -/
def Opening (A : ℝ) (L R r : ℕ) (p : ℤ) (Q : ↥S → SpinConfiguration N → ℝ)
    (H F : (SpinConfiguration N → ℝ) → ℝ) : Prop :=
  ∀ (e : Fin r) (t : ℤ) (u : ℝ), 1/R ≤ u → u ≤ 1 →
    Schatten.norm 4 (gram F (Cap.table A L R p Q H
      (Cap.slots A R p e (band S t u R)) univ)) ^ (1/2 : ℝ) ≤
        (r:ℝ) ^ (0.37 * (r:ℝ)) * u ^ (1/16 : ℝ)

/-- The initial theorem before summing over the polynomially many mirrors. -/
def StartAtom (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ a : ℝ, 0 < a → a ≤ 1 → ∃ A₀ : ℝ, ∀ A ≥ A₀, ∃ κ₀ > 0, ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
    ∃ δ > (0:ℝ), ∃ η₁ > 0, ∀ η : ℝ, 0 < η → η ≤ η₁ → ∀ C₀ : ℝ,
    ∃ n₀ : ℕ, ∀ n ≥ n₀, Late i j ν η C₀ fun R => ∀ s : ℝ, 0 < s → s ≤ 1 →
      let D := slab s ((n:ℝ)^(-a)) R
      let L := firstOrder κ n
      let Q := scaled i j ν R D
      ∀ r, L ≤ r → r ≤ lastOrder A R → ∀ p ∈ planes D A R r,
        ∃ ζ : SpinConfiguration N → ℝ, Measurable ζ ∧ (∀ σ, ζ σ = 0 ∨ ζ σ = 1) ∧
          (∫ σ, (1 - ζ σ) ∂ν.toMeasure) ≤ Real.exp (-(r:ℝ)^δ) ∧
          ∀ h : SpinConfiguration N → ℝ, Measurable h → (∀ σ, 0 ≤ h σ ∧ h σ ≤ 1) →
            1/8 ≤ ∫ σ, h σ ∂ν.toMeasure → (∀ σ, h σ ≤ 2 * ζ σ) →
            LowSmall (tilted ν.toMeasure h) Q 0 R r A →
              Opening A L R r p Q (tilted ν.toMeasure h)
                (fun F => ∫ σ, ζ σ * F σ ∂ν.toMeasure)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal
end
