module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Prediction

/-! # Noisy test samples with compact physical support

For each tolerance the compact support, number of tests, coefficient
bound and noise law are chosen before the index or the observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Prediction

open QFTInfra.Foundation Critical Filter MeasureTheory Scaling Stress.Fixed Stress.Fixed.Construction
local notation "Ω" => SpinConfiguration 2

structure Sample (U : Set (Point 2)) (a t : Spacing) (C : ℝ) (m : ℕ) where
  sites : Finset Site
  inside : (sites : Set Site) ⊆ location a ⁻¹' U
  weight : Fin m → Site → ℝ
  color : Fin m → Fin 2
  bound : ∀ i x, x ∈ sites → |weight i x| ≤ C * a.val ^ 3 * t.val

variable {U : Set (Point 2)} {a₀ t : Spacing} {m : ℕ} {C d : ℝ} {noise : ProbabilityMeasure ℝ}

def Sample.signal (W : Sample U a₀ t C m) (σ : Ω) := fun i =>
  Signal.field W.sites (W.weight i) (W.color i) σ

def Sample.value (W : Sample U a₀ t C m) (noise : ProbabilityMeasure ℝ)
    (q : (Fin m → ℝ) → ℝ) := Gap.Report.smooth noise q ∘ W.signal

theorem Sample.continuous (W : Sample U a₀ t C m) : Continuous W.signal :=
  continuous_pi fun _ => Signal.continuous_field ..

theorem Sample.test (W : Sample U a₀ t C m) {q : (Fin m → ℝ) → ℝ}
    (hq : Gap.Report.Test q 1) : Gap.Report.Test (W.value noise q) 1 :=
  (Gap.Report.smooth_test noise hq).comp W.continuous.measurable

def Approximation (ν : ProbabilityMeasure Ω) (D : Set (Point 2)) (z : Spacing → Spacing)
    (a : ℕ → Spacing) (A : ℕ → Set Site) (Tests : ℕ → (Ω → ℝ) → Prop) : Prop :=
  ∀ d : ℝ, 0 < d →
    ∃ (U : Set (Point 2)) (m : ℕ) (C : ℝ) (noise : ProbabilityMeasure ℝ),
      IsCompact U ∧ U ⊆ D ∧ 0 < C ∧ noise.toMeasure ≪ volume ∧ ∀ᶠ i : ℕ in atTop,
      ∀ Y : Ω → ℝ, Tests i Y →
        ∃ (Z : Ω → ℝ) (W : Sample U (a i) (z (a i)) C m) (q : (Fin m → ℝ) → ℝ),
          Gap.Report.Test Z 1 ∧ Recovery.Prediction.Represents ν (A i) Y Z ∧
          Gap.Report.Test q 1 ∧ (∫ σ, |Z σ - W.value noise q σ| ∂ν.toMeasure) ≤ d

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Prediction
end
