module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Joint.Interior
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap.Input

/-! Uniform controller estimate on the same family as the static suborder estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control

open MeasureTheory Finset Report


variable {N : ℕ+}

/-- The cap on a family comes with its fixed-time estimates on the lower orders
of every tested rectangle. -/
def Screened (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ a : ℝ, 0 < a → a ≤ 1 → ∃ A₀ : ℝ, ∀ A ≥ A₀, ∃ κ₀ > 0, ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
    ∃ b > (0:ℝ), ∀ β > (0:ℝ), ∀ γ > (0:ℝ), ∃ η₁ > 0, ∀ η : ℝ, 0 < η → η ≤ η₁ →
    ∀ C₀ c C : ℝ, 0 < c → ∃ d D : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      Late i j ν η C₀ fun R => ∃ m₀ : ℕ, ∀ (s τ : ℝ), 0 < s → s ≤ 1 → 0 < τ → τ ≤ 1 →
        ∀ (K m : ℕ) (P : Report.Protocol ↥(slab s ((n:ℝ)^(-a)) R) K)
          (step : ↥(slab s ((n:ℝ)^(-a)) R) × Fin m ≃ Fin K), m₀ ≤ m →
          Report.Faces P (signal i j _) ν.toMeasure step R (unit i j ν R) τ γ c C →
            ∃ (I : Type) (_ : Fintype I)
              (𝒯 : Test i j ν R (firstOrder κ n) (lastOrder A R) A P I),
              Cover 𝒯 d (Real.exp (-((n:ℝ)^κ)^b)) ∧
              Pieces 𝒯 D (Real.exp (-((n:ℝ)^κ)^β)) (fee n) ∧
              ∃ d' : ℝ, Cap.Static 𝒯 d' ((n:ℝ)^(-4:ℝ))

/-- The same interior estimate, restricted to the families used in the screening proof. -/
def Uniform (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ c > (0:ℝ), ∃ δ > (0:ℝ), δ ≤ c ∧ δ ≤ 1/16 ∧ ∃ A₀ : ℝ, ∀ A ≥ A₀,
    ∃ κ₀ > (0:ℝ), ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∀ b > (0:ℝ), ∀ γ > (0:ℝ),
    ∃ η₁ > 0, ∀ η : ℝ, 0 < η → η ≤ η₁ → ∀ C₀ c₁ C₁ d D : ℝ, 0 < c₁ → ∀ p : ℕ,
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ C : ℝ, ∀ τ : ℝ, 0 < τ → τ ≤ 1 → Late i j ν η C₀ fun R =>
      ∃ m₀ : ℕ, ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ (K m : ℕ)
        (P : Protocol ↥(slab s (thickness n) R) K)
        (step : ↥(slab s (thickness n) R) × Fin m ≃ Fin K), m₀ ≤ m →
        Faces P (signal i j _) ν.toMeasure step R (unit i j ν R) τ γ c₁ C₁ →
        ∀ (I : Type) [Fintype I] (𝒯 : Test i j ν R (firstOrder κ n) (lastOrder A R) A P I)
          (e : ℝ), (Cover 𝒯 d e ∧ ∃ d' : ℝ, Cap.Static 𝒯 d' ((n:ℝ)^(-4:ℝ))) →
           ∀ hq, Interior 𝒯 hq m p b c δ D C τ

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control
end
