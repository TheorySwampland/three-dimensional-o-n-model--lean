module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Interface.Report

/-! The stability of the responses, non-gaussianity/positive/active.md (6), read
at first order. This is the output of the module 十二 of
research/phase-diagram/work/deficit.md which the closing step uses. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit

open MeasureTheory
open QuantumFieldTheory.SpinField.Critical (RealTest)

variable {N : ℕ+}

/-- The two blocks. -/
def blocks (φ : RealTest) (i j : Fin N) (R : ℕ) : Fin 2 → SpinConfiguration N → ℝ :=
  ![front φ i j R, rest φ i j R]

/-- The amplitudes of the slab as signals. -/
def signal (i j : Fin N) (S : Finset Site) (x : ↥S) : SpinConfiguration N → ℝ := amp i j x.val

/-- At a record the slab of depth `R * n ^ (-a)` can be read with the total strength `τ`
such that the kept responses of both blocks stay close to their initial values. The active
proportion `c` does not depend on `n` and `τ`. -/
def Response (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ ∃ η₁ : ℝ, 0 < η₁ ∧ ∀ η : ℝ, 0 < η → η ≤ η₁ → ∀ C₀ : ℝ,
    ∀ φ : RealTest, IsWindow φ → Behind φ → ∀ s : ℝ, 0 < s → s ≤ 1 →
      ∃ c > 0, ∀ p : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ C : ℝ, ∀ τ : ℝ, 0 < τ → τ ≤ 1 →
        ∃ R₀ : ℕ, ∀ R ≥ R₀, IsRecord (double i j ν) (1+η) C₀ R →
          ∃ (K m : ℕ) (P : Report.Protocol ↥(slab s ((n:ℝ)^(-a)) R) K)
            (G : Report.Record K → SpinConfiguration N → ℝ) (α : Fin K → Report.Record K → ℝ)
            (step : ↥(slab s ((n:ℝ)^(-a)) R) × Fin m ≃ Fin K),
            Report.Stable P (signal i j _) ν.toMeasure (blocks φ i j R) G α m step
              (unit i j ν R) τ c ((n:ℝ)^(-(p:ℝ))) (n * variance φ i ν R)
              (unit i j ν R * variance φ i ν R ^ 2 * (C * τ + (n:ℝ)^(-(p:ℝ))))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit
end
